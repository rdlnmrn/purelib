module

public import Purelib.Approximation.Gaussian.Process.Imaginary.Separation.Conjugate
public import Purelib.Approximation.Gaussian.Division.Prepared.Product
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Approximation.Gaussian.Division.Prepared.Rational
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Imaginary separation of a rotated real channel

For a channel operationally equivalent to its conjugate, the difference of
its rotation and the rotation's conjugate is twice the imaginary unit times
the original channel. An existing preparation of that original channel thus
prepares the actual conjugate difference of its rotation.
-/

public section

namespace Purelib.Approximation.Gaussian.Process.Imaginary.Separation

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The rotated conjugate difference agrees with the original channel times twice the imaginary unit.

The supplied comparison relates the actual channel to its actual conjugate.
Pointwise geometric sample agreement transports that comparison without
identifying process states or replacing the original rotated channel.
-/
def rotateDifference {channel : CoherentNamed}
    (real : NamedEquivalent channel.name channel.conj.name) :
    NamedEquivalent (conjugateDifference channel.rotate).name
      (channel.mul (Coherence.exact (imaginaryUnit + imaginaryUnit))).name := by
  let source := RealProjection.source channel
  let iApprox := GeometricApproximation.exact imaginaryUnit
  let twoIApprox := GeometricApproximation.exact (imaginaryUnit + imaginaryUnit)
  let rotated := iApprox.mul source
  let negConjRotated := rotated.conj.neg
  let diff := rotated.add negConjRotated
  let rhs := source.mul twoIApprox
  have original := RealProjection.equivalent channel real
  have iAgrees := Comparison.exact_agreesWith imaginaryUnit iApprox (fun _ => rfl)
  have twoIAgrees := Comparison.exact_agreesWith (imaginaryUnit + imaginaryUnit) twoIApprox (fun _ => rfl)
  have rotatedAgrees : NamedEquivalent channel.rotate.name rotated.toApproximation.toNamed :=
    Comparison.mul_agreesWith (Coherence.exact imaginaryUnit) channel iApprox source rotated
      iAgrees original (fun index => GeometricApproximation.mul_sample iApprox source index)
  have conjAgrees := CoherentNamed.conj_geometric rotated rotatedAgrees
  have negConjAgrees := Comparison.neg_agreesWith channel.rotate.conj rotated.conj negConjRotated
    conjAgrees (fun index => GeometricApproximation.neg_sample rotated.conj index)
  have diffAgrees := Comparison.add_agreesWith channel.rotate channel.rotate.conj.neg
    rotated negConjRotated diff rotatedAgrees negConjAgrees
    (fun index => GeometricApproximation.add_sample rotated negConjRotated index)
  have rhsAgrees := Comparison.mul_agreesWith channel (Coherence.exact (imaginaryUnit + imaginaryUnit))
    source twoIApprox rhs original twoIAgrees
    (fun index => GeometricApproximation.mul_sample source twoIApprox index)
  have same := Sequence.Equivalence.approximationEquivalentOfSamplesEq diff.toApproximation
    rhs.toApproximation (by
      intro index
      change diff.sample index = rhs.sample index
      dsimp only [diff, negConjRotated, rotated, rhs, iApprox, twoIApprox]
      rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
        GeometricApproximation.conj_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
        GeometricApproximation.exact_sample]
      have him : (source.sample index).im = 0 := RealProjection.source_sample_im channel index
      apply Basic.ext
      · change (imaginaryUnit * source.sample index).re + -(imaginaryUnit * source.sample index).conj.re =
          (source.sample index * (imaginaryUnit + imaginaryUnit)).re
        simp only [Basic.Canonical.conj, Basic.mul_re, Basic.add_re, Basic.add_im, imaginaryUnit, him]
        ring1
      · change (imaginaryUnit * source.sample index).im + -(imaginaryUnit * source.sample index).conj.im =
          (source.sample index * (imaginaryUnit + imaginaryUnit)).im
        simp only [Basic.Canonical.conj, Basic.mul_im, Basic.add_re, Basic.add_im, imaginaryUnit, him]
        ring1)
  exact diffAgrees.trans (same.toNamed.trans rhsAgrees.symm)

/-- Flatten an operational equivalence so runtime comparison only refines the two endpoint streams. -/
private def flattenEquivalent {left right : Sequence.ApproximationData}
    (equivalent : Equivalence.Equivalent left right) : Equivalence.Equivalent left right where
  compare leftStart rightStart target positive :=
    let step : Rational := target / 32
    have stepPos : 0 < step :=
      Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 32)
    let leftIndex := left.refineIndex leftStart step stepPos
    let rightIndex := right.refineIndex rightStart step stepPos
    { leftIndex := leftIndex
      rightIndex := rightIndex
      left_ge := left.refineIndex_ge leftStart step stepPos
      right_ge := right.refineIndex_ge rightStart step stepPos
      close := by
        intro leftLater rightLater leftOrder rightOrder
        have leftSmall : left.radiusSq leftIndex < step := left.refineIndex_accurate leftStart step stepPos
        have rightSmall : right.radiusSq rightIndex < step := right.refineIndex_accurate rightStart step stepPos
        have inner := equivalent.compare leftIndex rightIndex step stepPos
        have leftA := left.later_close leftOrder
        have leftB := left.later_close inner.left_ge
        rw [Norm.Bounds.normSq_sub_symm] at leftB
        have leftPair : Norm.Basic.normSq (left.sample leftLater - left.sample inner.leftIndex) < 4 * step := by
          calc
            Norm.Basic.normSq (left.sample leftLater - left.sample inner.leftIndex)
                ≤ 2 * (Norm.Basic.normSq (left.sample leftLater - left.sample leftIndex) +
                    Norm.Basic.normSq (left.sample leftIndex - left.sample inner.leftIndex)) :=
                  Norm.Bounds.normSq_sub_le_via _ _ _
            _ ≤ 2 * (left.radiusSq leftIndex + left.radiusSq leftIndex) :=
                  Arithmetic.mul_le_mul_of_nonneg_left_direct
                    (Arithmetic.add_le_add_direct leftA leftB) (by decide)
            _ < 2 * (step + step) :=
                  Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
                    (Arithmetic.add_lt_add_direct leftSmall leftSmall)
            _ = 4 * step := by ring1
        have midPair : Norm.Basic.normSq (left.sample inner.leftIndex - right.sample inner.rightIndex) < step :=
          inner.close (Nat.le_refl _) (Nat.le_refl _)
        have rightA := right.later_close inner.right_ge
        have rightB := right.later_close rightOrder
        rw [Norm.Bounds.normSq_sub_symm] at rightB
        have rightPair : Norm.Basic.normSq (right.sample inner.rightIndex - right.sample rightLater) < 4 * step := by
          calc
            Norm.Basic.normSq (right.sample inner.rightIndex - right.sample rightLater)
                ≤ 2 * (Norm.Basic.normSq (right.sample inner.rightIndex - right.sample rightIndex) +
                    Norm.Basic.normSq (right.sample rightIndex - right.sample rightLater)) :=
                  Norm.Bounds.normSq_sub_le_via _ _ _
            _ ≤ 2 * (right.radiusSq rightIndex + right.radiusSq rightIndex) :=
                  Arithmetic.mul_le_mul_of_nonneg_left_direct
                    (Arithmetic.add_le_add_direct rightA rightB) (by decide)
            _ < 2 * (step + step) :=
                  Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
                    (Arithmetic.add_lt_add_direct rightSmall rightSmall)
            _ = 4 * step := by ring1
        have tailPair : Norm.Basic.normSq (left.sample inner.leftIndex - right.sample rightLater) < 10 * step := by
          calc
            Norm.Basic.normSq (left.sample inner.leftIndex - right.sample rightLater)
                ≤ 2 * (Norm.Basic.normSq (left.sample inner.leftIndex - right.sample inner.rightIndex) +
                    Norm.Basic.normSq (right.sample inner.rightIndex - right.sample rightLater)) :=
                  Norm.Bounds.normSq_sub_le_via _ _ _
            _ < 2 * (step + 4 * step) :=
                  Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
                    (Arithmetic.add_lt_add_direct midPair rightPair)
            _ = 10 * step := by ring1
        have totalBound : Norm.Basic.normSq (left.sample leftLater - right.sample rightLater) < 28 * step := by
          calc
            Norm.Basic.normSq (left.sample leftLater - right.sample rightLater)
                ≤ 2 * (Norm.Basic.normSq (left.sample leftLater - left.sample inner.leftIndex) +
                    Norm.Basic.normSq (left.sample inner.leftIndex - right.sample rightLater)) :=
                  Norm.Bounds.normSq_sub_le_via _ _ _
            _ < 2 * (4 * step + 10 * step) :=
                  Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
                    (Arithmetic.add_lt_add_direct leftPair tailPair)
            _ = 28 * step := by ring1
        have stepLe : 28 * step ≤ target := by
          dsimp only [step]
          rw [Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
          have coeff : (28 : Rational) * (32 : Rational)⁻¹ ≤ 1 := by
            decide +kernel
          calc
            28 * (target * 32⁻¹) = (28 * 32⁻¹) * target := by ring1
            _ ≤ 1 * target :=
              Arithmetic.mul_le_mul_of_nonneg_right_direct coeff positive.le
            _ = target := by ring1
        exact totalBound.trans_le stepLe }

/-- Prepare the actual rotated conjugate difference from the same original prepared real channel.

The nonzero exact scalar is prepared once. The product preparation consumes
the original prepared presentation, and the finite comparison transports it
to the original rotation's actual conjugate difference.
-/
def prepareRotateDifference {channel : CoherentNamed}
    (real : NamedEquivalent channel.name channel.conj.name) (prepared : Division.Prepared channel) :
    Division.Prepared (conjugateDifference channel.rotate) :=
  let factor := RationalSidecar.exact (imaginaryUnit + imaginaryUnit)
  let product := prepared.mul (factor.prepare (by decide +kernel))
  let transported := product.transport (rotateDifference real).symm
  { transported with equivalent := flattenEquivalent transported.equivalent }

/-- Construct the original rotation's finite imaginary separation and its paid observations.

Both the original prepared channel and its operational realness remain
inputs. The returned observations belong to the preparation of the actual
rotated conjugate difference produced from those same inputs.
-/
def ofPreparedReal {channel : CoherentNamed}
    (real : NamedEquivalent channel.name channel.conj.name) (prepared : Division.Prepared channel) :=
  ofConjugatePrepared (prepareRotateDifference real prepared)

end Purelib.Approximation.Gaussian.Process.Imaginary.Separation

end
