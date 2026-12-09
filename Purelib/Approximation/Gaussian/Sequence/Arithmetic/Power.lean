module

public import Purelib.Approximation.Gaussian.Sequence.Name
public import Purelib.Approximation.Gaussian.Name.Coherent.Power
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
public import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Finite powers of Gaussian sample approximations

Pointwise powers reuse the original sample at its original index. The
retained disk bound supplies the power variation coefficient and the finite
refinement request. The named arithmetic comparison keeps both processes.
-/

public section

namespace Purelib.Approximation.Gaussian.Sequence.Arithmetic.Power

open Purelib
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Sequence.Name
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Power.Bounds

/-- The positive refinement factor for a finite power on the original bounded sample disk. -/
@[expose] def factor (source : ApproximationData) (exponent : Nat) : Fraction.Rational :=
  1 + Data.Gaussian.Power.Bounds.ApproximationQuotientVariation.powerSlope source.centerBound exponent

/-- The power refinement factor is positive, including exponent zero. -/
theorem factor_positive (source : ApproximationData) (exponent : Nat) : 0 < factor source exponent :=
  Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
    (Data.Gaussian.Power.Bounds.ApproximationQuotientVariation.powerSlope_nonnegative
      source.centerBound_nonneg exponent)

/-- Raise each original finite sample to a natural power with a certified finite refinement request.

One original sample supplies each powered sample. The center bound and
movement factor are computed from that same approximation's retained bound. -/
@[expose] def approximation (source : ApproximationData) (exponent : Nat) : ApproximationData where
  sample index := source.sample index ^ exponent
  radiusSq index := factor source exponent * source.radiusSq index
  radiusSq_nonneg index := Order.Arithmetic.mul_nonneg_direct
    (factor_positive source exponent).le (source.radiusSq_nonneg index)
  later_close := by
    intro earlier later order
    have powerMovement := Data.Gaussian.Power.Bounds.ApproximationQuotientVariation.normSq_pow_sub_pow_le
      source.centerBound_nonneg exponent (source.sample_bounded later) (source.sample_bounded earlier)
    have slopeNonnegative := Data.Gaussian.Power.Bounds.ApproximationQuotientVariation.powerSlope_nonnegative
      source.centerBound_nonneg exponent
    have slopeAtMost :
        Data.Gaussian.Power.Bounds.ApproximationQuotientVariation.powerSlope source.centerBound exponent ≤
          factor source exponent :=
      (Fraction.Field.zero_add _).symm.trans_le
        (Order.Arithmetic.add_le_add_right_direct (by decide) _)
    exact powerMovement.trans
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (source.later_close order) slopeNonnegative).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct slopeAtMost
          (source.radiusSq_nonneg earlier)))
  refineIndex current target positive := source.refineIndex current (target / factor source exponent)
    (Fraction.Order.Field.div_pos_direct positive (factor_positive source exponent))
  refineIndex_ge current target positive := source.refineIndex_ge current (target / factor source exponent)
    (Fraction.Order.Field.div_pos_direct positive (factor_positive source exponent))
  refineIndex_accurate := by
    intro current target positive
    let input := target / factor source exponent
    have inputPositive := Fraction.Order.Field.div_pos_direct positive (factor_positive source exponent)
    calc
      factor source exponent * source.radiusSq (source.refineIndex current input inputPositive) <
          factor source exponent * input :=
        Order.Arithmetic.mul_lt_mul_of_pos_left_direct (factor_positive source exponent)
          (source.refineIndex_accurate current input inputPositive)
      _ = target := by
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (factor_positive source exponent).ne'
  centerBound := source.centerBound ^ exponent
  centerBound_nonneg := Order.Arithmetic.pow_nonneg_direct source.centerBound_nonneg exponent
  sample_bounded := by
    intro index
    rw [Data.Gaussian.Power.normSq_pow]
    exact Order.Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _)
      (source.sample_bounded index) exponent

/-- Equivalent input readings give equivalent scalar powers in a supplied same-index output cache.

One retained comparison pays the input displacement after division by a
positive power-slope factor. The output reads its supplied cache through
the exact scalar sample law; no named or geometric power is prepared.
-/
def equivalent_of_samples (first reference result : ApproximationData) (exponent : Nat)
    (inputs : Equivalent first reference)
    (samples : ∀ index, result.sample index = reference.sample index ^ exponent) :
    Equivalent (approximation first exponent) result :=
  let radius := first.centerBound + reference.centerBound
  have radiusNonnegative : 0 ≤ radius :=
    Order.Arithmetic.add_le_add_direct first.centerBound_nonneg reference.centerBound_nonneg
  have firstBound : first.centerBound ≤ radius :=
    ((Fraction.Field.add_comm first.centerBound 0).trans (Fraction.Field.zero_add _)).symm.trans_le
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) reference.centerBound_nonneg)
  have referenceBound : reference.centerBound ≤ radius :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Order.Arithmetic.add_le_add_direct first.centerBound_nonneg (Fraction.Order.Basic.le_refl _))
  let slope := ApproximationQuotientVariation.powerSlope radius exponent
  have slopeNonnegative : 0 ≤ slope :=
    ApproximationQuotientVariation.powerSlope_nonnegative radiusNonnegative exponent
  let multiplier := 1 + slope
  have multiplierPositive : 0 < multiplier :=
    Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) slopeNonnegative
  have slopeAtMost : slope ≤ multiplier :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Order.Arithmetic.add_le_add_right_direct (by decide) _)
  { compare := fun leftStart rightStart target positive =>
      let inputTarget := target / multiplier
      have inputPositive : 0 < inputTarget := Order.Field.div_pos_direct positive multiplierPositive
      let paid := inputs.compare leftStart rightStart inputTarget inputPositive
      { leftIndex := paid.leftIndex
        rightIndex := paid.rightIndex
        left_ge := paid.left_ge
        right_ge := paid.right_ge
        close := by
          intro leftLater rightLater leftOrder rightOrder
          have powerBound := ApproximationQuotientVariation.normSq_pow_sub_pow_le
            radiusNonnegative exponent ((first.sample_bounded leftLater).trans firstBound)
            ((reference.sample_bounded rightLater).trans referenceBound)
          have enlarged := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct slopeAtMost
            (Norm.Basic.normSq_nonneg (first.sample leftLater - reference.sample rightLater))
          have strict := Order.Arithmetic.mul_lt_mul_of_pos_left_direct multiplierPositive
            (paid.close leftOrder rightOrder)
          have canceled : multiplier * inputTarget = target :=
            (Fraction.Field.mul_comm _ _).trans
              (Fraction.Field.div_mul_cancel_of_ne target multiplier multiplierPositive.ne')
          have close : Norm.Basic.normSq (first.sample leftLater ^ exponent -
              reference.sample rightLater ^ exponent) < target :=
            ((powerBound.trans enlarged).trans_lt strict).trans_eq canceled
          change Norm.Basic.normSq (first.sample leftLater ^ exponent - result.sample rightLater) < target
          exact Eq.mpr (congrArg (fun value : Canonical =>
            Norm.Basic.normSq (first.sample leftLater ^ exponent - value) < target) (samples rightLater)) close } }

/-- Pointwise powering reads exactly the displayed power of the original sample at the same index. -/
theorem approximation_sample (source : ApproximationData) (exponent index : Nat) :
    (approximation source exponent).sample index = source.sample index ^ exponent := rfl

/-- Named repeated multiplication agrees with the same original pointwise-powered approximation.

The comparison retains the arithmetic process, the original approximation,
and each finite multiplication bridge used to reach the powered samples. -/
@[expose] def positivePower_toApproximation (source : ApproximationData) :
    (count : Nat) → NamedEquivalent
      (Name.Coherent.Power.positivePower (CoherentNamed.ofApproximation source) count).name
      (approximation source (count + 1)).toNamed
  | 0 => Equivalence.approximationEquivalent_toNamed
      (Equivalence.approximationEquivalentOfSamplesEq source (approximation source 1)
        (by intro index; change source.sample index = source.sample index ^ 1; rw [pow_one]))
  | count + 1 => by
      let previous := CoherentNamed.ofApproximation (approximation source (count + 1))
      let original := CoherentNamed.ofApproximation source
      have replacePrevious := Congruence.coherentMul_respects
        (Name.Coherent.Power.positivePower original count) previous original original
        (positivePower_toApproximation source count) (NamedEquivalent.refl original.name)
      have pointwise := Multiplication.Bridge.mulToNamed_equivalent_pointwise
        (approximation source (count + 1)) source (approximation source (count + 1 + 1))
        (by intro index; change source.sample index ^ (count + 1 + 1) =
          source.sample index ^ (count + 1) * source.sample index; rw [pow_succ])
      exact replacePrevious.trans pointwise

end Purelib.Approximation.Gaussian.Sequence.Arithmetic.Power
