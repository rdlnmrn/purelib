module

public import Purelib.Approximation.Gaussian.Geometric.Apart
public import Purelib.Approximation.Gaussian.Geometric.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
public import Purelib.Approximation.Gaussian.Division.Cancellation
public import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Geometry.Projective.Chordal.Reciprocal
import Purelib.Geometry.Projective.Homography.Norm
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Reciprocal samples of retained apart geometric streams

The original positive candidate quadrance floor makes every original sample
invertible. Exact Gaussian quotients and the same movement certificate give
a geometric reciprocal program. Operational cancellation identifies that
program with division through the original prepared parameter name.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Field
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Rational.Geometric

/-- Equivalent reciprocal readings identify the original bounded affine streams.

Chordal inversion pays the affine displacement by the two original sample quadrances.
A single rescaled request to the reciprocal streams supplies both independent tail indices. -/
def equivalentOfReciprocalReadings (first second firstReading secondReading : GeometricApproximation)
    (firstNonzero : ∀ i, first.sample i ≠ 0) (secondNonzero : ∀ j, second.sample j ≠ 0)
    (firstInv : ∀ i, firstReading.sample i = (first.sample i)⁻¹)
    (secondInv : ∀ j, secondReading.sample j = (second.sample j)⁻¹)
    (readings : Equivalent firstReading.toApproximation secondReading.toApproximation) :
    Equivalent first.toApproximation second.toApproximation where
  compare leftStart rightStart target positive := by
    let factor := first.centerBound * second.centerBound
    have factorPos : 0 < factor := Arithmetic.mul_pos_direct
      ((Gaussian.Norm.Basic.normSq_pos (firstNonzero 0)).trans_le (first.sample_bounded 0))
      ((Gaussian.Norm.Basic.normSq_pos (secondNonzero 0)).trans_le (second.sample_bounded 0))
    let paid := readings.compare leftStart rightStart (target / factor) (Fraction.Order.Field.div_pos_direct
      positive factorPos)
    refine ⟨paid.leftIndex, paid.rightIndex, paid.left_ge, paid.right_ge, ?_⟩
    intro i j hi hj
    have close := (Fraction.Order.Field.lt_div_iff_pos factorPos).mp (paid.close hi hj)
    change Gaussian.Norm.Basic.normSq (firstReading.sample i - secondReading.sample j) * factor < target at close
    rw [firstInv i, secondInv j] at close
    have weights := Arithmetic.mul_le_mul_direct (first.sample_bounded i) (second.sample_bounded j)
      (Gaussian.Norm.Basic.normSq_nonneg _) first.centerBound_nonneg
    have displacement := Geometry.Projective.Chordal.Reciprocal.affine_displacement (firstNonzero i) (secondNonzero j)
    exact displacement.symm.trans_lt ((Arithmetic.mul_le_mul_of_nonneg_left_direct weights
      (Gaussian.Norm.Basic.normSq_nonneg _)).trans_lt close)

/-- Invert the same original geometric samples using their retained positive quadrance floor.

The movement scale divides twice the original scale by the squared floor.
The sample bound divides the exact unit quadrance by that same floor; no
new root sampling or completed value is used.
-/
@[expose] def reciprocal (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    GeometricApproximation where
  sample index := 1 / input.sample index
  errorScale := 2 * input.errorScale / (apart.lowerSq * apart.lowerSq)
  errorScale_nonneg := Fraction.Order.Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) input.errorScale_nonneg)
    (Arithmetic.mul_nonneg_direct apart.positive.le apart.positive.le)
  later_close := by
    intro earlier later order
    change Gaussian.Norm.Basic.normSq (1 * (input.sample later)⁻¹ - 1 * (input.sample earlier)⁻¹) ≤ _
    rw [Gaussian.Basic.one_mul, Gaussian.Basic.one_mul]
    have bound := Geometry.Projective.Homography.normSq_inv_sub_inv_le apart.positive apart.positive
      (input.sample_lower apart later) (input.sample_lower apart earlier)
    have invNonneg := (Fraction.Order.Field.inv_pos_direct apart.positive).le
    have factor := Arithmetic.mul_nonneg_direct invNonneg invNonneg
    have sharp := bound.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct (input.later_close order)
      factor).trans_eq (quarterRadius_mul _ _ _))
    apply sharp.trans
    apply quarterRadius_scale_mono
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ factor
    exact (Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Fraction.Rational) ≤ 2)
        input.errorScale_nonneg)
  centerBound := 1 / apart.lowerSq
  centerBound_nonneg := Fraction.Order.Field.div_nonneg_direct (by decide) apart.positive.le
  sample_bounded := by
    intro index
    rw [Gaussian.Field.normSq_div _ _ (input.sample_nonzero apart index), Gaussian.Norm.Basic.normSq_one]
    exact Fraction.Order.Field.div_le_div_of_nonneg_left_direct (by decide) apart.positive
      (input.sample_lower apart index)

/-- Each reciprocal program sample is the original sample's exact Gaussian quotient into one. -/
theorem reciprocal_sample (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : (input.reciprocal apart).sample index = 1 / input.sample index := rfl

/-- Each reciprocal program sample is the actual installed Gaussian inverse of its original sample. -/
theorem reciprocal_sample_inv (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : (input.reciprocal apart).sample index = (input.sample index)⁻¹ := by
  change 1 * (input.sample index)⁻¹ = (input.sample index)⁻¹
  exact Gaussian.Basic.one_mul _

/-- Equivalent apart geometric parameters have equivalent pointwise reciprocal streams.

The two streams retain independent lower bounds and receive independent tail indices. -/
def reciprocal_respects (first second : GeometricApproximation)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (parameters : Equivalent first.toApproximation second.toApproximation) :
    Equivalent (first.reciprocal firstApart).toApproximation (second.reciprocal secondApart).toApproximation := by
  have nonzero (source : GeometricApproximation) (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.toApproximation).name.process) (i : Nat) :
      (source.reciprocal apart).sample i ≠ 0 := by
    rw [source.reciprocal_sample_inv]
    exact Gaussian.Basic.Canonical.inv_ne_zero (source.sample_nonzero apart i)
  have reverse (source : GeometricApproximation) (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.toApproximation).name.process) (i : Nat) :
      source.sample i = ((source.reciprocal apart).sample i)⁻¹ := by
    rw [source.reciprocal_sample_inv, Gaussian.Basic.Canonical.inv_inv_nonzero _ (source.sample_nonzero apart i)]
  exact equivalentOfReciprocalReadings _ _ first second (nonzero first firstApart) (nonzero second secondApart)
    (reverse first firstApart) (reverse second secondApart) parameters

/-- A supplied reciprocal stream agrees with division through the same retained actual unit value.

The original unit comparison and actual whole-ball apartness are consumed
as values. Synchronized multiplication and original cancellation preserve
both input owners without preparing another division-safe name.
-/
@[expose] def reciprocal_equivalent_of_value (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (value : CoherentNamed) (valueApart : Name.Basic.Named.Apart value.name)
    (inputEquivalent : NamedEquivalent input.toApproximation.toNamed value.name)
    (reciprocal : GeometricApproximation)
    (samples : ∀ index, reciprocal.sample index = 1 / input.sample index) :
    NamedEquivalent reciprocal.toApproximation.toNamed
      (CoherentNamed.div (CoherentNamed.Coherence.exact 1) value valueApart).name := by
  let reciprocalName := CoherentNamed.ofApproximation reciprocal.toApproximation
  let inputName := CoherentNamed.ofApproximation input.toApproximation
  let inverse := CoherentNamed.div (CoherentNamed.Coherence.exact 1) value valueApart
  have pointwise := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    reciprocal.toApproximation input.toApproximation (Sequence.Constant.constantApproximation 1) (by
      intro index
      have read := congrArg (fun value : Gaussian.Basic.Canonical => value * input.sample index) (samples index)
      exact ((ExplicitField.div_mul_cancel 1 (input.sample_nonzero apart index)).symm.trans read.symm))
  have replace := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    reciprocalName reciprocalName value inputName (NamedEquivalent.refl _) inputEquivalent.symm
  have products := replace.trans (pointwise.trans (Sequence.Name.Exact.exact_toConstantNamed 1).symm)
  exact Division.Cancellation.coherentMul_cancel_right value reciprocalName inverse valueApart
    (products.trans (Division.Cancellation.reciprocal_mul_cancel value valueApart).symm)

/-- A supplied actual reciprocal stream agrees with original prepared division through its same sample law.

The source stream and its original candidate apartness are unchanged.
The comparison consumes the actual supplied reciprocal cache, retaining
the original synchronized product and whole-ball cancellation schedule.
-/
@[expose] def reciprocal_equivalent_of_samples (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (reciprocal : GeometricApproximation)
    (samples : ∀ index, reciprocal.sample index = 1 / input.sample index) :
    NamedEquivalent reciprocal.toApproximation.toNamed
      (CoherentNamed.div (CoherentNamed.Coherence.exact 1) (input.prepared apart)
        (input.preparedApart apart)).name :=
  input.reciprocal_equivalent_of_value apart (input.prepared apart) (input.preparedApart apart)
    (input.preparedEquivalent apart) reciprocal samples

/-- The original reciprocal samples agree with the actual apartness-certified reciprocal of the prepared input.

Synchronized multiplication cancels every exact sample against its same
original input sample. The input preparation comparison transports that
identity to its actual division denominator, whose retained apartness
cancels both products without selecting a completed value.
-/
@[expose] def reciprocal_equivalent (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (input.reciprocal apart).toApproximation.toNamed
      (CoherentNamed.div (CoherentNamed.Coherence.exact 1) (input.prepared apart)
        (input.preparedApart apart)).name :=
  input.reciprocal_equivalent_of_samples apart (input.reciprocal apart) (input.reciprocal_sample apart)

/-- A bounded nonzero scalar and its supplied reciprocal reading give the inverse upper-bound floor. -/
private theorem reciprocal_sample_lower (bound : Fraction.Rational)
    (source output : Gaussian.Basic.Canonical) (nonzero : source ≠ 0)
    (bounded : Gaussian.Norm.Basic.normSq source ≤ bound) (read : output = 1 / source) :
    1 / bound ≤ Gaussian.Norm.Basic.normSq output := by
  have quotient := Gaussian.Field.normSq_div 1 source nonzero
  rewrite [Gaussian.Norm.Basic.normSq_one] at quotient
  have norm : Gaussian.Norm.Basic.normSq output = 1 / Gaussian.Norm.Basic.normSq source :=
    (congrArg Gaussian.Norm.Basic.normSq read).trans quotient
  exact (Fraction.Order.Field.div_le_div_of_nonneg_left_direct (by decide)
    (Gaussian.Norm.Basic.normSq_pos nonzero) bounded).trans_eq norm.symm

/-- A supplied reciprocal sample program retains a positive candidate floor from the same input bound.

The actual output stream is supplied as a value. The original input's
positive sample floor makes its retained upper quadrance bound positive,
so its reciprocal is a uniform floor for these same reciprocal readings.
-/
def reciprocal_possibleApart_of_samples (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (output : GeometricApproximation) (samples : ∀ index, output.sample index = 1 / input.sample index) :
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation output.toApproximation).name.process :=
  have positive : 0 < input.centerBound :=
    (Gaussian.Norm.Basic.normSq_pos (input.sample_nonzero apart 0)).trans_le (input.sample_bounded 0)
  output.possibleApart (1 / input.centerBound) (Fraction.Order.Field.div_pos_direct (by decide) positive)
    (fun index => reciprocal_sample_lower input.centerBound (input.sample index) (output.sample index)
      (input.sample_nonzero apart index) (input.sample_bounded index) (samples index))

/-- Two supplied original reciprocal sample laws identify the actual twice-inverted output with the original input. -/
def reciprocal_involution_of_samples (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (reciprocal twice : GeometricApproximation)
    (firstSamples : ∀ index, reciprocal.sample index = 1 / input.sample index)
    (secondSamples : ∀ index, twice.sample index = 1 / reciprocal.sample index) :
    Equivalent twice.toApproximation input.toApproximation :=
  Sequence.Equivalence.approximationEquivalentOfSamplesEq twice.toApproximation input.toApproximation (by
    intro index
    have first : reciprocal.sample index = (input.sample index)⁻¹ :=
      (firstSamples index).trans (Gaussian.Basic.one_mul _)
    have second : twice.sample index = (reciprocal.sample index)⁻¹ :=
      (secondSamples index).trans (Gaussian.Basic.one_mul _)
    exact second.trans ((congrArg (fun value : Gaussian.Basic.Canonical => value⁻¹) first).trans
      (Gaussian.Basic.Canonical.inv_inv_nonzero _ (input.sample_nonzero apart index))))

/-- Each finite power of reciprocal samples equals the original sample's exact inverse power. -/
theorem reciprocal_power_sample (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (count index : Nat) : ((input.reciprocal apart).power count).sample index = (input.sample index ^ count)⁻¹ := by
  rw [GeometricApproximation.power_sample, input.reciprocal_sample_inv apart index]
  exact (Gaussian.Power.inv_pow (input.sample index) (input.sample_nonzero apart index) count).symm

/-- Repeated division through the original prepared stream agrees with its reciprocal sample power times the numerator.

Both programs retain the original numerator and parameter preparation.
The reciprocal comparison transports the finite named power, and the same
synchronized geometric power supplies its actual displayed sample program.
-/
@[expose] def divPower_equivalent (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (numerator : CoherentNamed) (count : Nat) :
    NamedEquivalent (CoherentNamed.divPower numerator (input.prepared apart) (input.preparedApart apart) count).name
      (CoherentNamed.mul (CoherentNamed.ofApproximation ((input.reciprocal apart).power count).toApproximation)
        numerator).name := by
  let reciprocalName := CoherentNamed.ofApproximation (input.reciprocal apart).toApproximation
  let inverse := CoherentNamed.div (CoherentNamed.Coherence.exact 1) (input.prepared apart) (input.preparedApart apart)
  let powerName := CoherentNamed.ofApproximation ((input.reciprocal apart).power count).toApproximation
  have powers := (Name.Coherent.Power.namedPower_respects inverse reciprocalName
    (input.reciprocal_equivalent apart).symm count).trans
      ((input.reciprocal apart).power_equivalent_namedPower count).symm
  exact (CoherentNamed.divPower.by_reciprocal_power numerator (input.prepared apart) (input.preparedApart apart)
    count).trans
      (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (Name.Coherent.Power.namedPower inverse count) powerName numerator numerator powers (NamedEquivalent.refl _))

/-- Decode the original source and numerator clocks of one actual prepared-quotient observation.

The quotient is supplied with its exact cache identity. Its own sampled
process state determines two independent indices; the denominator's
apartified state retains its original geometric source index.
-/
def preparedQuotientClocks (denominator numerator : GeometricApproximation)
    (possible : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation denominator.toApproximation).name.process)
    (quotient : {value : CoherentNamed // value = CoherentNamed.div
      (CoherentNamed.ofApproximation numerator.toApproximation) (denominator.prepared possible)
        (denominator.preparedApart possible)}) (stage : Nat) : Nat × Nat :=
  let observed := Process.Sampling.stateAt quotient.val.name.process quotient.val.name.state stage
  let original := Eq.mp (congrArg (fun value : CoherentNamed => value.name.process.State) quotient.property) observed
  (original.2.source, original.1)

/-- The actual quotient observation divides its two original geometric readings at their decoded clocks.

The ordinary quotient process is sampled directly. The statement does not
replace it with the separate equal-index sampled-quotient approximation,
and it asserts no equality between the source and numerator indices.
-/
theorem preparedQuotientClocks_sample (denominator numerator : GeometricApproximation)
    (possible : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation denominator.toApproximation).name.process)
    (quotient : {value : CoherentNamed // value = CoherentNamed.div
      (CoherentNamed.ofApproximation numerator.toApproximation) (denominator.prepared possible)
        (denominator.preparedApart possible)}) (stage : Nat) :
    (Name.Sampling.approximation quotient.val.name).sample stage =
      numerator.sample (denominator.preparedQuotientClocks numerator possible quotient stage).2 /
        denominator.sample (denominator.preparedQuotientClocks numerator possible quotient stage).1 := by
  rcases quotient with ⟨value, same⟩
  cases same
  rfl

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
