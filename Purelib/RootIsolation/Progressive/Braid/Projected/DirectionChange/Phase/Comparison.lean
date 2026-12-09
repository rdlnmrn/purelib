module
public import Purelib.Approximation.Gaussian.Equivalence.NamedComparison

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.Comparison
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.SmallWidth
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Compare exact algebraic crossing phases by their original gap products

For endpoint gaps A and B, the phase is A divided by A+B. Two original
phases can therefore be compared through the two retained algebraic
cross products. Positive denominator floors let both exact agreements
and rejections of agreement transport to the actual phase streams.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Approximation.Gaussian.Equivalence (NamedComparison)

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Name.Coherent
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian
open Basic (Canonical)
open Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (AlgebraicReading readingGap)

/-- A uniform scalar bound on same-stage distances transfers a retained finite comparison.

The old comparison selects two paid floors. A single common later stage
also pays both new sample tails, so the result compares the original
streams for arbitrary requested starts and tolerance.
-/
private def equivalentOfScaledDistance (left right originalLeft originalRight : GeometricApproximation)
    (factor : Rational) (factorNonnegative : 0 ≤ factor)
    (difference : ∀ index, normSq (left.sample index - right.sample index) ≤
      factor * normSq (originalLeft.sample index - originalRight.sample index))
    (original : Equivalent originalLeft.toApproximation originalRight.toApproximation) :
    Equivalent left.toApproximation right.toApproximation := by
  refine ⟨fun leftStart rightStart target targetPositive => ?_⟩
  let coefficient : Rational := 6 + 4 * factor
  have coefficientNonnegative : 0 ≤ coefficient :=
    (show (0 : Rational) = 0 + 0 by ring1).le.trans
      (Arithmetic.add_le_add_direct (by decide +kernel)
        (Arithmetic.mul_nonneg_direct (by decide +kernel) factorNonnegative))
  let precision := SmallWidth.shrinkingWidth coefficient target
  have precisionPositive : 0 < precision := SmallWidth.shrinkingWidth_pos coefficientNonnegative targetPositive
  let compared := original.compare 0 0 precision precisionPositive
  let scale := left.errorScale + right.errorScale
  have scaleNonnegative : 0 ≤ scale :=
    (show (0 : Rational) = 0 + 0 by ring1).le.trans
      (Arithmetic.add_le_add_direct left.errorScale_nonneg right.errorScale_nonneg)
  let base := max (max leftStart rightStart) (max compared.leftIndex compared.rightIndex)
  let common := Search.firstQuarterBelow scale base precision
  have pastBase : base ≤ common := Search.firstQuarterBelow_ge scale base precision
  have pastStarts : max leftStart rightStart ≤ common := (Data.Nat.Order.le_max_left _ _).trans pastBase
  have pastComparison : max compared.leftIndex compared.rightIndex ≤ common :=
    (Data.Nat.Order.le_max_right _ _).trans pastBase
  have accuracy : quarterRadius scale common < precision :=
    Search.firstQuarterBelow_accurate scale scaleNonnegative base precision precisionPositive
  refine ⟨common, common, (Data.Nat.Order.le_max_left _ _).trans pastStarts,
    (Data.Nat.Order.le_max_right _ _).trans pastStarts, ?_⟩
  intro i j iAfter jAfter
  have leftScale : left.errorScale ≤ scale := by
    have paid := Arithmetic.add_le_add_direct (le_refl left.errorScale) right.errorScale_nonneg
    exact (show left.errorScale = left.errorScale + 0 by ring1).le.trans paid
  have rightScale : right.errorScale ≤ scale := by
    have paid := Arithmetic.add_le_add_direct left.errorScale_nonneg (le_refl right.errorScale)
    exact (show right.errorScale = 0 + right.errorScale by ring1).le.trans paid
  have leftTail := (left.later_close iAfter).trans
    ((quarterRadius_scale_mono leftScale common).trans accuracy.le)
  have rightTail := (right.later_close jAfter).trans
    ((quarterRadius_scale_mono rightScale common).trans accuracy.le)
  rw [Norm.Bounds.normSq_sub_symm] at rightTail
  have oldClose := compared.close (leftLater := common) (rightLater := common)
    ((Data.Nat.Order.le_max_left _ _).trans pastComparison) ((Data.Nat.Order.le_max_right _ _).trans pastComparison)
  have newClose := (difference common).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct oldClose.le factorNonnegative)
  have bounded := Norm.Bounds.normSq_sub_le_weighted_sum
    (left.sample i) (left.sample common) (right.sample common) (right.sample j)
    precision (factor * precision) precision leftTail newClose rightTail
  exact (bounded.trans_eq (by unfold coefficient; ring1)).trans_lt
    (SmallWidth.coefficient_mul_shrinkingWidth_lt coefficientNonnegative targetPositive)

/-- Equality of the original channels compares the same residual sample streams. -/
private def residualEquivalent (left right : AlgebraicReading)
    (same : NamedEquivalent left.1.name right.1.name) :
    Equivalent left.2.residual.source.toApproximation right.2.residual.source.toApproximation :=
  (Equivalent.toNamed_sampling left.2.residual.source.toApproximation).symm.trans
    (Equivalent.trans (left.2.residual.equivalent.symm.trans (same.trans right.2.residual.equivalent))
      (Equivalent.toNamed_sampling right.2.residual.source.toApproximation))

variable {first last : Rational} {aBox bBox cBox dBox : Box}
  {ab : Crossing first last aBox bBox} {cd : Crossing first last cBox dBox}
  {a b c d : AlgebraicReading}

/-- The two retained cross products computed from the same original endpoint gap caches. -/
public structure PhaseProducts (left : ab.Phase a b) (right : cd.Phase c d) where
  /-- The first gap of the left phase multiplied by the final gap of the right phase. -/
  forward : {value : AlgebraicReading //
    value = ⟨_, left.initial.val.2.mul right.final.val.2⟩}
  /-- The first gap of the right phase multiplied by the final gap of the left phase. -/
  backward : {value : AlgebraicReading //
    value = ⟨_, right.initial.val.2.mul left.final.val.2⟩}

namespace PhaseProducts

variable {left : ab.Phase a b} {right : cd.Phase c d}

/-- Materialize the two algebraic products once from both unchanged phase inputs. -/
public def build (left : ab.Phase a b) (right : cd.Phase c d) : PhaseProducts left right :=
  ⟨⟨⟨_, left.initial.val.2.mul right.final.val.2⟩, rfl⟩,
    ⟨⟨_, right.initial.val.2.mul left.final.val.2⟩, rfl⟩⟩

/-- A retained product of purely real readings computes the same rational product. -/
private theorem real_mul (left right : Rational) :
    (⟨left, 0⟩ : Canonical) * (⟨right, 0⟩ : Canonical) = ⟨left * right, 0⟩ := by
  apply Basic.ext
  · rw [Basic.mul_re]
    change left * right - (0 : Rational) * 0 = left * right
    ring1
  · rw [Basic.mul_im]
    change left * 0 + (0 : Rational) * right = 0
    ring1

/-- The forward cache reads the actual first-left and final-right geometric gaps. -/
public theorem forward_sample (products : PhaseProducts left right) (index : Nat) :
    products.forward.val.sample index =
      (⟨readingGap first (a.sample index) (b.sample index) *
        readingGap last (d.sample index) (c.sample index), 0⟩ : Canonical) := by
  rw [products.forward.property]
  change (left.initial.val.2.arithmetic .mul right.final.val.2).residual.source.sample index = _
  rw [Algebraic.Sidecar.arithmetic_sample]
  change left.initial.val.sample index * right.final.val.sample index = _
  rw [left.initial_sample, right.final_sample]
  exact real_mul _ _

/-- The backward cache reads the actual first-right and final-left geometric gaps. -/
public theorem backward_sample (products : PhaseProducts left right) (index : Nat) :
    products.backward.val.sample index =
      (⟨readingGap first (c.sample index) (d.sample index) *
        readingGap last (b.sample index) (a.sample index), 0⟩ : Canonical) := by
  rw [products.backward.property]
  change (right.initial.val.2.arithmetic .mul left.final.val.2).residual.source.sample index = _
  rw [Algebraic.Sidecar.arithmetic_sample]
  change right.initial.val.sample index * left.final.val.sample index = _
  rw [right.initial_sample, left.final_sample]
  exact real_mul _ _

/-- Multiplication by both positive denominators clears the two original phase quotients. -/
private theorem clearDenominators (a b c d : Rational) (first : a + b ≠ 0) (second : c + d ≠ 0) :
    (a / (a + b) - c / (c + d)) * ((a + b) * (c + d)) = a * d - c * b := by
  calc
    _ = (a / (a + b) * (a + b)) * (c + d) - (c / (c + d) * (c + d)) * (a + b) := by ring1
    _ = a * (c + d) - c * (a + b) := by
      rw [Fraction.Field.div_mul_cancel_of_ne a _ first, Fraction.Field.div_mul_cancel_of_ne c _ second]
    _ = _ := by ring1

/-- The signed product discrepancy is the signed phase discrepancy times both original totals. -/
public theorem sample_difference (products : PhaseProducts left right) (index : Nat) :
    products.forward.val.sample index - products.backward.val.sample index =
      (left.source.sample index - right.source.sample index) *
        (left.total.val.sample index * right.total.val.sample index) := by
  have first := left.floor_pos.trans_le (left.total_floor index)
  have last := right.floor_pos.trans_le (right.total_floor index)
  rw [left.total_sample] at first
  rw [right.total_sample] at last
  rw [products.forward_sample, products.backward_sample, left.sample, right.sample, left.total_sample,
    right.total_sample, real_mul]
  apply Basic.ext
  · rw [Basic.sub_re, Basic.mul_re, Basic.sub_re]
    unfold Purelib.Geometry.Rational.Box.Rotation.crossingParameter
    have paid := clearDenominators _ _ _ _ first.ne' last.ne'
    exact paid.symm.trans (by ring1)
  · rw [Basic.sub_im, Basic.mul_im, Basic.sub_im, Basic.sub_re]
    ring1

/-- Comparing the real crossed products at any original stage gives exactly the order of the two phases there. -/
public theorem sample_order (products : PhaseProducts left right) (index : Nat) :
    (left.source.sample index).re < (right.source.sample index).re ↔
      (products.forward.val.sample index).re < (products.backward.val.sample index).re := by
  let total := (left.total.val.sample index).re * (right.total.val.sample index).re
  have positive : 0 < total := Arithmetic.mul_pos_direct
    (left.floor_pos.trans_le (left.total_floor index)) (right.floor_pos.trans_le (right.total_floor index))
  have discrepancy : (products.forward.val.sample index).re - (products.backward.val.sample index).re =
      ((left.source.sample index).re - (right.source.sample index).re) * total := by
    have same := congrArg Canonical.re (products.sample_difference index)
    rw [Basic.sub_re] at same
    refine same.trans ?_
    unfold total
    rw [left.total_sample, right.total_sample, real_mul, Basic.mul_re, Basic.sub_re]
    change _ * _ - (left.source.sample index - right.source.sample index).im * 0 = _
    ring1
  constructor
  · intro earlier
    apply Arithmetic.lt_of_sub_neg_direct
    rw [discrepancy]
    have strict := Arithmetic.mul_lt_mul_of_pos_right_direct (Arithmetic.sub_neg_direct earlier) positive
    exact strict.trans_eq (by ring1)
  · intro earlier
    apply Arithmetic.lt_of_sub_neg_direct
    apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := total)
    · rw [← discrepancy]
      exact (Arithmetic.sub_neg_direct earlier).trans_eq (by ring1)
    · exact positive

/-- Clearing the denominators scales the squared phase discrepancy by their original quadrances. -/
private theorem norm_difference (products : PhaseProducts left right) (index : Nat) :
    normSq (products.forward.val.sample index - products.backward.val.sample index) =
      normSq (left.source.sample index - right.source.sample index) *
        normSq (left.total.val.sample index * right.total.val.sample index) := by
  rw [products.sample_difference]
  exact Norm.Basic.normSq_mul _ _

/-- The computed positive denominator floor pays a uniform bound of phase difference by product difference. -/
private theorem phase_le (products : PhaseProducts left right) (index : Nat) :
    normSq (left.source.sample index - right.source.sample index) ≤
      (left.floor ^ 2 * right.floor ^ 2)⁻¹ *
        normSq (products.forward.val.sample index - products.backward.val.sample index) := by
  have leftPositive : 0 < left.floor ^ 2 :=
    (Arithmetic.mul_pos_direct left.floor_pos left.floor_pos).trans_eq (by ring1)
  have rightPositive : 0 < right.floor ^ 2 :=
    (Arithmetic.mul_pos_direct right.floor_pos right.floor_pos).trans_eq (by ring1)
  have positive := Arithmetic.mul_pos_direct leftPositive rightPositive
  have denominator := Arithmetic.mul_le_mul_direct (left.total_norm index) (right.total_norm index)
    rightPositive.le (Norm.Basic.normSq_nonneg _)
  rw [← Norm.Basic.normSq_mul] at denominator
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct denominator
    (Norm.Basic.normSq_nonneg (left.source.sample index - right.source.sample index))
  rw [← products.norm_difference index] at paid
  have divided := (Field.le_div_iff_pos positive).mpr paid
  exact divided.trans_eq (by rw [Fraction.Field.div_eq_mul_inv_direct]; ring1)

/-- The retained total magnitude bounds pay the comparison in the opposite direction. -/
private theorem products_le (products : PhaseProducts left right) (index : Nat) :
    normSq (products.forward.val.sample index - products.backward.val.sample index) ≤
      (left.total.val.centerBound * right.total.val.centerBound) *
        normSq (left.source.sample index - right.source.sample index) := by
  rw [products.norm_difference, Norm.Basic.normSq_mul]
  have denominator := Arithmetic.mul_le_mul_direct (left.total.val.sample_bounded index)
    (right.total.val.sample_bounded index) (Norm.Basic.normSq_nonneg _) left.total.val.centerBound_nonneg
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct denominator
    (Norm.Basic.normSq_nonneg _)).trans_eq (by ring1)

/-- Exact agreement of both cross products gives the same phase on both original streams. -/
public def samePhase (products : PhaseProducts left right)
    (same : NamedEquivalent products.forward.val.1.name products.backward.val.1.name) :
    NamedEquivalent left.value.name right.value.name :=
  let positive : 0 < left.floor ^ 2 * right.floor ^ 2 :=
    Arithmetic.mul_pos_direct
      ((Arithmetic.mul_pos_direct left.floor_pos left.floor_pos).trans_eq (by ring1))
      ((Arithmetic.mul_pos_direct right.floor_pos right.floor_pos).trans_eq (by ring1))
  (equivalentOfScaledDistance left.source right.source products.forward.val.2.residual.source
    products.backward.val.2.residual.source _ (Field.inv_pos_direct positive).le
    products.phase_le (residualEquivalent products.forward.val products.backward.val same)).toNamed

/-- Agreement of the original phase streams forces the same comparison of the retained crossed products. -/
public def sameProducts (products : PhaseProducts left right)
    (same : NamedEquivalent left.value.name right.value.name) :
    NamedEquivalent products.forward.val.1.name products.backward.val.1.name :=
  let original := (Equivalent.toNamed_sampling left.source.toApproximation).symm.trans
    (Equivalent.trans same (Equivalent.toNamed_sampling right.source.toApproximation))
  let equivalent := equivalentOfScaledDistance products.forward.val.2.residual.source
    products.backward.val.2.residual.source left.source right.source _
    (Arithmetic.mul_nonneg_direct left.total.val.centerBound_nonneg right.total.val.centerBound_nonneg)
    products.products_le original
  products.forward.val.2.residual.equivalent.trans (equivalent.toNamed.trans
    products.backward.val.2.residual.equivalent.symm)

/-- A checked distinction of the two original crossed products rules out simultaneous phases. -/
public theorem phasesApart (products : PhaseProducts left right)
    (distinct : ¬ Nonempty (NamedEquivalent products.forward.val.1.name products.backward.val.1.name)) :
    ¬ Nonempty (NamedEquivalent left.value.name right.value.name) :=
  fun ⟨same⟩ => distinct ⟨products.sameProducts same⟩

/-- The magnitude ceilings of the two original totals bound the denominator product quadrance. -/
@[expose] public def denominatorCeiling (_products : PhaseProducts left right) : Rational :=
  left.total.val.centerBound * right.total.val.centerBound

/-- Both total streams have a positive ceiling because their samples pay positive lower bounds. -/
private theorem denominatorCeiling_pos (products : PhaseProducts left right) : 0 < products.denominatorCeiling := by
  have leftPositive : 0 < left.floor ^ 2 :=
    (Arithmetic.mul_pos_direct left.floor_pos left.floor_pos).trans_eq (by ring1)
  have rightPositive : 0 < right.floor ^ 2 :=
    (Arithmetic.mul_pos_direct right.floor_pos right.floor_pos).trans_eq (by ring1)
  exact Arithmetic.mul_pos_direct
    (leftPositive.trans_le ((left.total_norm 0).trans (left.total.val.sample_bounded 0)))
    (rightPositive.trans_le ((right.total_norm 0).trans (right.total.val.sample_bounded 0)))

/-- Quantitative separation of the two actual phase streams after a paid original sample floor. -/
public structure Apart (products : PhaseProducts left right)
    (prepared : Division.Prepared (Difference.difference products.forward.val.1 products.backward.val.1)) where
  /-- An actual stage at which the original crossed-product readback pays separation. -/
  stage : Nat
  /-- The transferred strictly positive squared gap uses the actual denominator ceilings. -/
  positive : 0 < (prepared.apart.certificate.lowerSq / 4) / products.denominatorCeiling
  /-- The same computed phase gap holds at every later original sample stage. -/
  lower : ∀ {index}, stage ≤ index →
    (prepared.apart.certificate.lowerSq / 4) / products.denominatorCeiling ≤
      normSq (left.source.sample index - right.source.sample index)

/-- Pay phase apartness directly from the actual original crossed-product difference presentation. -/
private def apartOfSource (products : PhaseProducts left right)
    (prepared : Division.Prepared (Difference.difference products.forward.val.1 products.backward.val.1))
    (source : GeometricApproximation)
    (equivalent : NamedEquivalent (Difference.difference products.forward.val.1 products.backward.val.1).name
      source.toApproximation.toNamed)
    (readback : ∀ index, source.sample index =
      products.backward.val.sample index - products.forward.val.sample index) : products.Apart prepared := by
  let floor := prepared.apart.certificate.lowerSq / 4
  have floorPositive : 0 < floor := Data.Rat.Bounds.Quarter.quarter_pos prepared.apart.certificate.positive
  let linked := Equivalent.trans (Equivalent.toNamed_sampling source.toApproximation).symm
    (equivalent.symm.trans prepared.equivalent)
  let compared := linked.compare 0 0 floor floorPositive
  let point := (Name.Sampling.approximation prepared.denominator.name).sample compared.rightIndex
  have pointLower : prepared.apart.certificate.lowerSq ≤ normSq point :=
    prepared.apart.certificate.lower _ (prepared.denominator.name.process.possible_inside
      (Process.Sampling.witnessAt_possible _ _ _))
  refine ⟨compared.leftIndex, Field.div_pos_direct floorPositive products.denominatorCeiling_pos, ?_⟩
  intro index later
  have close := compared.close (leftLater := index) (rightLater := compared.rightIndex) later (Nat.le_refl _)
  change normSq (source.sample index - point) < floor at close
  have fourPaid := (Field.lt_div_iff_pos (by decide +kernel : (0 : Rational) < 4)).mp close
  have relative : 4 * normSq (source.sample index - point) ≤ normSq point :=
    (show (4 : Rational) * normSq (source.sample index - point) =
      normSq (source.sample index - point) * 4 by ring1).le.trans (fourPaid.le.trans pointLower)
  have lowerFloor : floor ≤ normSq point / 4 := by
    apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr
    exact pointLower.trans_eq (Fraction.Field.div_mul_cancel_of_ne (normSq point) 4 (by decide +kernel)).symm
  have observed := lowerFloor.trans (Norm.Bounds.lower_of_tail (source.sample index) point relative)
  rw [readback, Norm.Bounds.normSq_sub_symm] at observed
  apply (Field.div_le_iff_pos products.denominatorCeiling_pos).mpr
  exact observed.trans ((products.products_le index).trans_eq (by unfold denominatorCeiling; ring1))

/-- The original difference program reads backward minus forward at every unchanged stage. -/
private theorem difference_sample (products : PhaseProducts left right) (index : Nat) :
    (products.forward.val.2.differenceSource products.backward.val.2).sample index =
      products.backward.val.sample index - products.forward.val.sample index := by
  unfold Algebraic.Sidecar.differenceSource
  rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample]
  change products.backward.val.sample index + (-1 : Canonical) * products.forward.val.sample index = _
  apply Basic.ext
  · rw [Basic.add_re, Basic.mul_re, Basic.sub_re]
    change _ + ((-1 : Rational) * _ - 0 * _) = _
    ring1
  · rw [Basic.add_im, Basic.mul_im, Basic.sub_im]
    change _ + ((-1 : Rational) * _ + 0 * _) = _
    ring1

/-- Quantitative apartness on the actual phase samples from the prepared original product difference. -/
public def apart (products : PhaseProducts left right)
    (prepared : Division.Prepared (Difference.difference products.forward.val.1 products.backward.val.1)) :
    products.Apart prepared :=
  let original := products.forward.val.2.differenceProgram products.backward.val.2
  products.apartOfSource prepared original.source original.equivalent
    (fun index => (congrArg (fun source : GeometricApproximation => source.sample index) original.source_eq).trans
      (products.difference_sample index))

/-- The exact product verdict pays either the same phase or separation of the original phase names. -/
@[expose] public def Readback (products : PhaseProducts left right)
    (comparison : NamedComparison products.forward.val.1 products.backward.val.1) : Type :=
  match comparison with
  | .equal _ => NamedEquivalent left.value.name right.value.name
  | .distinct prepared _ => products.Apart prepared

/-- Transport a checked comparison from its exact retained crossed products to the original phases. -/
public def readback (products : PhaseProducts left right)
    (comparison : NamedComparison products.forward.val.1 products.backward.val.1) :
    products.Readback comparison :=
  match comparison with
  | .equal same => products.samePhase same
  | .distinct prepared _ => products.apart prepared

/-- Perform the complete original algebraic comparison of the same cached gap products. -/
public def compare (products : PhaseProducts left right) :
    (result : Algebraic.Sidecar.Compared.Materialized products.forward.val.2 products.backward.val.2) ×
      products.Readback result.comparison :=
  let result := products.forward.val.2.compareMaterialized products.backward.val.2
  ⟨result, products.readback result.comparison⟩

/-- A finite initial observation retains its typed unresolved result or the phase apartness it actually pays. -/
@[expose] public def InitialReadback (products : PhaseProducts left right)
    (attempt : Algebraic.Sidecar.InitialComparison products.forward.val.2 products.backward.val.2) : Type :=
  match attempt.outcome with
  | .distinct _ prepared _ _ _ => products.Apart prepared
  | .inconclusive _ _ => Unit

/-- Inspect the actual crossed-product difference at the original start without claiming equality on failure.

The inconclusive case retains both original products, the compared state,
its ball and the failure of its sufficient separation test. The complete
comparison can use those same products when requested.
-/
public def inspect (products : PhaseProducts left right) :
    (attempt : Algebraic.Sidecar.InitialComparison products.forward.val.2 products.backward.val.2) ×
      products.InitialReadback attempt :=
  let attempt := products.forward.val.2.compareInitial products.backward.val.2
  let result : products.InitialReadback attempt :=
    match found : attempt.outcome with
    | .distinct _ prepared _ _ _ => by
        unfold InitialReadback
        rw [found]
        apply products.apartOfSource prepared attempt.source attempt.equivalent
        intro index
        rw [attempt.source_eq, attempt.left_eq, attempt.right_eq]
        exact products.difference_sample index
    | .inconclusive _ _ => by
        unfold InitialReadback
        rw [found]
        exact ()
  ⟨attempt, result⟩

end PhaseProducts

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
