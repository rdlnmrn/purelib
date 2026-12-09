module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Approximation.Gaussian.Geometric.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent.Apart
public import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Data.Gaussian.Norm.Separation
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction

/-!
# Division preparation of retained geometric Gaussian streams

A positive lower bound on the original samples bounds every candidate of
their finite-request process. Whole-ball preparation retains that exact
process and its actual samples, and its comparison records operational
agreement with the original stream's coherent name.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence

/-- Every original geometric sample meets its retained candidate quadrance floor. -/
theorem sample_lower (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : apart.lowerSq ≤ Gaussian.Norm.Basic.normSq (input.sample index) :=
  apart.lower (show (CoherentNamed.ofApproximation input.toApproximation).name.process.State from index)
    (input.toApproximation.sample_possible index)

/-- A positive retained candidate quadrance floor makes every original geometric sample nonzero. -/
theorem sample_nonzero (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) : input.sample index ≠ 0 := by
  intro zero
  have positive := apart.positive.trans_le (input.sample_lower apart index)
  rw [zero, Gaussian.Norm.Basic.normSq_zero] at positive
  exact (lt_irrefl _ positive).elim

/-- A positive sample quadrance floor bounds every possible reading of the same retained geometric process. -/
@[expose] def possibleApart (input : GeometricApproximation) (lower : Rat.Fraction.Rational)
    (positive : 0 < lower) (bounded : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (input.sample index)) :
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process where
  lowerSq := lower
  positive := positive
  lower := by
    intro state candidate possible
    change input.toApproximation.Possible state candidate at possible
    rcases possible with ⟨index, _later, rfl⟩
    exact bounded index

/-- The exact geometric program of a nonzero Gaussian point retains its exact positive candidate quadrance floor. -/
@[expose] def exactPossibleApart (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (GeometricApproximation.exact point).toApproximation).name.process :=
  (GeometricApproximation.exact point).possibleApart (Gaussian.Norm.Basic.normSq point)
    (Gaussian.Norm.Basic.normSq_pos nonzero) (fun _ => le_refl _)

/-- Prepare the original geometric process for division using its retained candidate quadrance floor. -/
@[expose] def prepared (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    CoherentNamed :=
  (CoherentNamed.ofApproximation input.toApproximation).apartify apart

/-- The prepared geometric name has whole-ball apartness for its exact original process preparation. -/
@[expose] def preparedApart (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Name.Basic.Named.Apart (input.prepared apart).name :=
  { certificate := Process.Apart.Preparation.apartifyApart apart }

/-- The prepared geometric name agrees operationally with its same original finite sample program. -/
@[expose] def preparedEquivalent (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent (CoherentNamed.ofApproximation input.toApproximation).name (input.prepared apart).name :=
  (CoherentNamed.ofApproximation input.toApproximation).apartifyEquivalent apart

/-- A finite original sample floor with candidate apartness for that same retained geometric tail.

The original stream remains the index. The certificate applies to its actual
maximum-index samples, preserving their program and conservative bounds.
-/
@[expose] def ApartTail (input : GeometricApproximation) : Type :=
  (floor : Nat) × Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation (input.tail floor).toApproximation).name.process

namespace ApartTail

/-- Retain an explicit original sample floor and positive lower bound for every maximum-index sample. -/
@[expose] def ofLower (input : GeometricApproximation) (floor : Nat) (lower : Fraction.Rational)
    (positive : 0 < lower)
    (bounded : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (input.sample (max floor index))) : ApartTail input :=
  ⟨floor, (input.tail floor).possibleApart lower positive bounded⟩

section

open Purelib.Approximation.Rational.Geometric

/-- A retained positive reading and its paid movement allowance certify the same original tail.

The supplied reading is identified with the sample at the supplied floor.
All later samples stay within one quarter of its retained positive budget,
so the original Gaussian tail law gives a quarter-budget lower bound.
The constructor performs no sampling, finite search or stream preparation.
-/
def ofReading (input : GeometricApproximation) (floor : Nat) (reading : Gaussian.Basic.Canonical)
    (reading_eq : reading = input.sample floor) (lower : Fraction.Rational) (positive : 0 < lower)
    (readingLower : lower ≤ Gaussian.Norm.Basic.normSq reading)
    (paid : quarterRadius input.errorScale floor ≤ lower / 4) :
    ApartTail input :=
  ofLower input floor (lower / 4) (Fraction.Order.Field.div_pos_direct positive (by decide)) (by
    intro index
    have distance : Gaussian.Norm.Basic.normSq (input.sample (max floor index) - reading) ≤ lower / 4 :=
      ((congrArg (fun actual : Gaussian.Basic.Canonical =>
        Gaussian.Norm.Basic.normSq (input.sample (max floor index) - actual)) reading_eq).trans_le
          (input.later_close (Data.Nat.Order.le_max_left floor index))).trans paid
    have small : 4 * Gaussian.Norm.Basic.normSq (input.sample (max floor index) - reading) ≤
        Gaussian.Norm.Basic.normSq reading := by
      calc
        _ ≤ 4 * (lower / 4) :=
          Order.Arithmetic.mul_le_mul_of_nonneg_left_direct distance (by decide)
        _ = (lower / 4) * 4 := Fraction.Field.mul_comm _ _
        _ = lower := Fraction.Field.div_mul_cancel_of_ne lower 4 (by decide)
        _ ≤ _ := readingLower
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct readingLower
      (show (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹ by decide)).trans
        (Gaussian.Norm.Bounds.lower_of_tail _ _ small))

/-- Certification from a saved reading retains its supplied original sampling floor. -/
theorem ofReading_floor (input : GeometricApproximation) (floor : Nat) (reading : Gaussian.Basic.Canonical)
    (reading_eq : reading = input.sample floor) (lower : Fraction.Rational) (positive : 0 < lower)
    (readingLower : lower ≤ Gaussian.Norm.Basic.normSq reading)
    (paid : quarterRadius input.errorScale floor ≤ lower / 4) :
    (ofReading input floor reading reading_eq lower positive readingLower paid).1 = floor := by
  rfl

/-- The certified tail's candidate quadrance is one quarter of the supplied reading budget. -/
theorem ofReading_lowerSq (input : GeometricApproximation) (floor : Nat) (reading : Gaussian.Basic.Canonical)
    (reading_eq : reading = input.sample floor) (lower : Fraction.Rational) (positive : 0 < lower)
    (readingLower : lower ≤ Gaussian.Norm.Basic.normSq reading)
    (paid : quarterRadius input.errorScale floor ≤ lower / 4) :
    (ofReading input floor reading reading_eq lower positive readingLower paid).2.lowerSq = lower / 4 := by
  rfl

end

/-- Transport a positive candidate floor to a finite tail of an operationally equivalent original stream.

One comparison at a quarter of the reference floor computes the retained
source index. The Gaussian tail bound then gives a quarter-reference floor
for every actual source sample beyond that index.
-/
@[expose] def ofEquivalent (input reference : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation reference.toApproximation).name.process)
    (equivalent : Equivalent input.toApproximation reference.toApproximation) : ApartTail input :=
  let target := apart.lowerSq / 4
  have positive : 0 < target := Fraction.Order.Field.div_pos_direct apart.positive (by decide)
  let comparison := equivalent.compare 0 0 target positive
  ⟨comparison.leftIndex, (input.tail comparison.leftIndex).possibleApart target positive (by
    intro index
    have distance := comparison.close
      (Data.Nat.Order.le_max_left comparison.leftIndex index) (Nat.le_refl comparison.rightIndex)
    have lower := reference.sample_lower apart comparison.rightIndex
    have small : 4 * Gaussian.Norm.Basic.normSq
        (input.sample (max comparison.leftIndex index) - reference.sample comparison.rightIndex) ≤
        Gaussian.Norm.Basic.normSq (reference.sample comparison.rightIndex) := by
      calc
        _ ≤ 4 * target := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct distance.le (by decide)
        _ = target * 4 := by ring1
        _ = apart.lowerSq := Fraction.Field.div_mul_cancel_of_ne apart.lowerSq 4 (by decide)
        _ ≤ _ := lower
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct lower
      (show (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹ by decide)).trans
        (Gaussian.Norm.Bounds.lower_of_tail _ _ small))⟩

/-- Operational tail transport retains one quarter of the actual reference's positive candidate floor. -/
theorem ofEquivalent_lowerSq (input reference : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation reference.toApproximation).name.process)
    (equivalent : Equivalent input.toApproximation reference.toApproximation) :
    (ofEquivalent input reference apart equivalent).2.lowerSq = apart.lowerSq / 4 := by
  rfl

/-- A positive tail of an actual sample product bounds the same original left factor away from zero.

The supplied product retains both actual geometric programs and their
pointwise sample law. The original right program's cached upper bound,
incremented by one, gives a positive divisor without another observation.
-/
def leftFactor (left right product : GeometricApproximation)
    (samples : ∀ index, product.sample index = left.sample index * right.sample index)
    (retained : ApartTail product) : ApartTail left := by
  let upper := 1 + right.centerBound
  have upperPositive : 0 < upper := Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide) right.centerBound_nonneg
  have rightUpper : right.centerBound ≤ upper := by
    calc
      right.centerBound = 0 + right.centerBound := by ring1
      _ ≤ 1 + right.centerBound := Order.Arithmetic.add_le_add_right_direct (by decide) _
  let lower := retained.2.lowerSq / upper
  have lowerPositive : 0 < lower := Fraction.Order.Field.div_pos_direct retained.2.positive upperPositive
  exact ofLower left retained.1 lower lowerPositive (by
    intro index
    let stage := max retained.1 index
    have productLower : retained.2.lowerSq ≤ Gaussian.Norm.Basic.normSq (product.sample stage) :=
      (product.tail retained.1).sample_lower retained.2 index
    exact Gaussian.Norm.Bounds.factor_normSq_lower upperPositive
      ((right.sample_bounded stage).trans rightUpper)
      (productLower.trans_eq (congrArg Gaussian.Norm.Basic.normSq (samples stage))))

/-- Factor separation retains the same original product's finite tail floor. -/
theorem leftFactor_floor (left right product : GeometricApproximation)
    (samples : ∀ index, product.sample index = left.sample index * right.sample index)
    (retained : ApartTail product) : (leftFactor left right product samples retained).1 = retained.1 := by
  rfl

/-- The retained factor floor divides the original product floor by the incremented original right sample bound. -/
theorem leftFactor_lowerSq (left right product : GeometricApproximation)
    (samples : ∀ index, product.sample index = left.sample index * right.sample index)
    (retained : ApartTail product) :
    (leftFactor left right product samples retained).2.lowerSq =
      retained.2.lowerSq / (1 + right.centerBound) := by
  rfl

/-- Retain the same original geometric samples clamped at this certified finite floor. -/
@[expose] def samples {input : GeometricApproximation} (retained : ApartTail input) : GeometricApproximation :=
  input.tail retained.1

/-- Prepare this retained original tail for whole-ball division. -/
@[expose] def value {input : GeometricApproximation} (retained : ApartTail input) : CoherentNamed :=
  retained.samples.prepared retained.2

/-- The tail preparation has whole-ball apartness for its own retained process. -/
@[expose] def apart {input : GeometricApproximation} (retained : ApartTail input) :
    Name.Basic.Named.Apart retained.value.name :=
  retained.samples.preparedApart retained.2

/-- The prepared retained tail preserves its original geometric sampler's center bound. -/
theorem value_centerBound {input : GeometricApproximation} (retained : ApartTail input) :
    retained.value.name.process.centerBound = input.centerBound := by
  rfl

/-- Whole-ball preparation retains one eighth of the original tail's candidate quadrance floor. -/
theorem apart_lowerSq {input : GeometricApproximation} (retained : ApartTail input) :
    retained.apart.certificate.lowerSq = retained.2.lowerSq / 8 := by
  rfl

/-- The prepared retained tail agrees operationally with its original sample program. -/
@[expose] def equivalent {input : GeometricApproximation} (retained : ApartTail input) :
    NamedEquivalent input.toApproximation.toNamed retained.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed (input.tail_equivalent retained.1)).trans
    (retained.samples.preparedEquivalent retained.2)

/-- A positive retained difference floor rules out operational agreement of the two original geometric programs. -/
theorem not_equivalent {first second : GeometricApproximation} (retained : ApartTail (first.sub second)) :
    Equivalent first.toApproximation second.toApproximation → False := by
  intro same
  let comparison := same.compare retained.1 retained.1 retained.2.lowerSq retained.2.positive
  let index := max comparison.leftIndex comparison.rightIndex
  have leftOrder : comparison.leftIndex ≤ index := Data.Nat.Order.le_max_left _ _
  have rightOrder : comparison.rightIndex ≤ index := Data.Nat.Order.le_max_right _ _
  have floorOrder : retained.1 ≤ index := comparison.left_ge.trans leftOrder
  have lower := retained.samples.sample_lower retained.2 index
  change retained.2.lowerSq ≤ Gaussian.Norm.Basic.normSq ((first.sub second).sample (max retained.1 index)) at lower
  have maximum : max retained.1 index = index :=
    (Data.Nat.Order.max_eq_natMax _ _).trans (Nat.max_eq_right floorOrder)
  have original : (first.sub second).sample (max retained.1 index) = first.sample index - second.sample index :=
    (congrArg (fun position => (first.sub second).sample position) maximum).trans (first.sub_sample second index)
  have actualLower := lower.trans_eq (congrArg Gaussian.Norm.Basic.normSq original)
  exact (not_lt_of_ge actualLower (comparison.close leftOrder rightOrder))

end ApartTail

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
