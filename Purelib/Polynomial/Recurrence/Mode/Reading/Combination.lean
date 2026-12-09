module

public import Purelib.Polynomial.Recurrence.Mode.Reading.Selected
public import Purelib.Data.Vector.Dependent
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Weight
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Synchronized decay of original selected finite combinations

One finite maximum synchronizes the retained inside thresholds. Original
coefficient weights, mode errors and actual product-error coefficients then
prepare one positive endpoint tolerance for the reading of the same formal
combination at every coordinate of that common finite window.
-/

public section

namespace Purelib.Polynomial.Recurrence.Mode.Reading

open Purelib.Algebra.Ring (Weight GaussianReading)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Roots

variable {K : Type*} [CommRing K]

namespace Combination

/-- The original common-window coordinate stays within its retained complete source horizon. -/
@[expose] def index (start : Nat) {count : Nat} (offset : Fin count) : Fin (start + count) :=
  ⟨start + offset.val, Nat.add_lt_add_left offset.isLt start⟩

set_option genInjectivity false in
/-- Nonnegativity and defining equalities for a cached weighted-mode discrepancy `Column`. -/
structure ColumnLaws (weight : Weight K) (root : K) (gain : Rational) (order : Nat)
    (coefficientWeight : Rational) (start count : Nat)
    (parameters : Parameters weight root gain order (start + count))
    (modeWeights coefficients : Vec Rational count) (total : Rational) : Prop where
  /-- The fixed original gain is nonnegative. -/
  gainNonnegative : 0 ≤ gain
  /-- The original parameters use the same retained complete source horizon. -/
  parameters_eq : parameters = Parameters.prepare weight root gain gainNonnegative order (start + count)
  /-- Every bound consumes the same original retained power table and Pascal scalar. -/
  modeWeights_eq : ∀ offset, modeWeights offset = parameters.weightCoefficient (index start offset)
  /-- Each coefficient pays both actual product error and the original mode discrepancy. -/
  coefficients_eq : ∀ offset, coefficients offset = 2 * (coefficientWeight * modeWeights offset +
    gain * coefficientWeight * parameters.coefficients (index start offset))
  /-- The total consumes the same retained coefficient table. -/
  total_eq : total = sumFin (fun offset => coefficients offset)

set_option genInjectivity false in
/-- Cached source-fixed product discrepancies for one weighted mode on a common window.

The original root, order and coefficient weight remain indices. The mode's
original complete power/error parameters are prepared once. Actual source
mode-weight bounds and their product-error coefficients are materialized only at
the requested common-window coordinates, before observing a reading.
-/
structure Column (weight : Weight K) (root : K) (gain : Rational) (order : Nat)
    (coefficientWeight : Rational) (start count : Nat) where
  /-- The original finite mode parameters cover the same common window. -/
  parameters : Parameters weight root gain order (start + count)
  /-- The original cached source-mode weight bounds at the common-window coordinates. -/
  modeWeights : Vec Rational count
  /-- Materialized original weighted-product discrepancy coefficients. -/
  coefficients : Vec Rational count
  /-- The once-computed total of those actual common-window error coefficients. -/
  total : Rational
  /-- Nonnegativity and defining equalities for the cached column parameters and discrepancy totals. -/
  laws : ColumnLaws weight root gain order coefficientWeight start count parameters modeWeights coefficients total

constructive_injectivity Column

namespace Column

/-- Prepare one weighted mode's original finite coefficients without observing a reading. -/
@[expose] def prepare (weight : Weight K) (root : K) (gain : Rational) (gainNonnegative : 0 ≤ gain)
    (order : Nat) (coefficientWeight : Rational) (start count : Nat) :
    Column weight root gain order coefficientWeight start count :=
  let parameters := Parameters.prepare weight root gain gainNonnegative order (start + count)
  let modeWeights := vectorOfFn (fun offset : Fin count => parameters.weightCoefficient (index start offset))
  let coefficients := vectorOfFn (fun offset : Fin count => 2 * (coefficientWeight * modeWeights offset +
    gain * coefficientWeight * parameters.coefficients (index start offset)))
  let total := sumFin (fun offset => coefficients offset)
  { parameters, modeWeights, coefficients, total
    laws := by
      exact
        { gainNonnegative
          parameters_eq := rfl
          modeWeights_eq := fun offset => vectorOfFn_apply _ offset
          coefficients_eq := fun offset => vectorOfFn_apply _ offset
          total_eq := rfl } }

variable {weight : Weight K} {root : K} {gain coefficientWeight : Rational} {order start count : Nat}

/-- The fixed original gain is nonnegative. -/
theorem gainNonnegative (retained : Column weight root gain order coefficientWeight start count) :
    0 ≤ gain :=
  retained.laws.gainNonnegative

/-- The original parameters use the same retained complete source horizon. -/
theorem parameters_eq (retained : Column weight root gain order coefficientWeight start count) :
    retained.parameters =
      Parameters.prepare weight root gain retained.gainNonnegative order (start + count) :=
  retained.laws.parameters_eq

/-- Every bound consumes the same original retained power table and Pascal scalar. -/
theorem modeWeights_eq (retained : Column weight root gain order coefficientWeight start count)
    (offset : Fin count) :
    retained.modeWeights offset = retained.parameters.weightCoefficient (index start offset) :=
  retained.laws.modeWeights_eq offset

/-- Each coefficient pays both actual product error and the original mode discrepancy. -/
theorem coefficients_eq (retained : Column weight root gain order coefficientWeight start count)
    (offset : Fin count) :
    retained.coefficients offset = 2 * (coefficientWeight * retained.modeWeights offset +
      gain * coefficientWeight * retained.parameters.coefficients (index start offset)) :=
  retained.laws.coefficients_eq offset

/-- The total consumes the same retained coefficient table. -/
theorem total_eq (retained : Column weight root gain order coefficientWeight start count) :
    retained.total = sumFin (fun offset => retained.coefficients offset) :=
  retained.laws.total_eq

/-- Each stored discrepancy coefficient is nonnegative when its same source coefficient weight is. -/
theorem coefficient_nonnegative (retained : Column weight root gain order coefficientWeight start count)
    (nonnegative : 0 ≤ coefficientWeight) (offset : Fin count) : 0 ≤ retained.coefficients offset := by
  rewrite [retained.coefficients_eq, retained.modeWeights_eq]
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct nonnegative (retained.parameters.weightCoefficient_nonnegative _))
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct retained.gainNonnegative nonnegative)
        (retained.parameters.coefficient_nonnegative _)))

/-- The same retained coefficient total is nonnegative. -/
theorem total_nonnegative (retained : Column weight root gain order coefficientWeight start count)
    (nonnegative : 0 ≤ coefficientWeight) : 0 ≤ retained.total := by
  rewrite [retained.total_eq]
  exact weight_sum_nonnegative _ (retained.coefficient_nonnegative nonnegative)

/-- The retained total bounds every actual common-window discrepancy coefficient. -/
theorem coefficient_le_total (retained : Column weight root gain order coefficientWeight start count)
    (nonnegative : 0 ≤ coefficientWeight) (offset : Fin count) : retained.coefficients offset ≤ retained.total := by
  rewrite [retained.total_eq]
  exact entry_le_sumFin _ (retained.coefficient_nonnegative nonnegative) offset

/-- The actual same formal weighted mode pays its retained product and mode error at a common-window index. -/
theorem bound (retained : Column weight root gain order coefficientWeight start count)
    (coefficient : K) (coefficientWeight_eq : coefficientWeight = weight.value coefficient)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) (gain_eq : reading.gain = gain)
    (offset : Fin count) :
    Norm.Basic.normSq (reading.read (coefficient * entry root order (start + offset.val)) -
      reading.read coefficient * entry (reading.read root) order (start + offset.val)) ≤
        reading.error * retained.coefficients offset := by
  have bounded := retained.parameters.weighted_entry_bound reading gain_eq coefficient (index start offset)
  have modeWeightBound : weight.value (entry root order (start + offset.val)) ≤ retained.modeWeights offset :=
    (retained.parameters.weight_bound (index start offset)).trans_eq (retained.modeWeights_eq offset).symm
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct modeWeightBound (weight.nonnegative coefficient)
  have sumBound := Arithmetic.add_le_add_direct first
    (le_refl (gain * weight.value coefficient * retained.parameters.coefficients (index start offset)))
  have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound (by decide : (0 : Rational) ≤ 2))
      reading.errorNonnegative
  exact bounded.trans (multiplied.trans_eq (by
    rewrite [retained.coefficients_eq]
    exact congrArg (fun value => reading.error * (2 *
      (value * retained.modeWeights offset +
        gain * value * retained.parameters.coefficients (index start offset)))) coefficientWeight_eq.symm))

end Column

variable [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}

/-- The dependent original inside thresholds at the same selected-word occurrence orders. -/
abbrev Thresholds (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (ceilings : Vec Rational bank.blocks.length) (target : Rational) :=
  DependentVector (fun column : Fin selection.word.length =>
    Inside (ceilings (Selected.original selection column)) (occurrences.orders column) target)

/-- The source-fixed columns retain the same original roots, orders, coefficient weights and common window. -/
abbrev Columns (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (weight : Weight K) (gain : Rational) (coefficientWeights : Vec Rational selection.word.length)
    (start count : Nat) :=
  DependentVector (fun column : Fin selection.word.length => Column weight
    (bank.block (Selected.original selection column)).point gain (occurrences.orders column)
    (coefficientWeights column) start count)

set_option genInjectivity false in
/-- Nonnegativity and defining equalities for a selected combination's coefficient weight cache. -/
structure WeightsLaws [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}
    (selection : Word.Selection bank) (weight : Weight K) (gain : Rational)
    (coefficients : Vec K selection.word.length)
    (coefficientWeights : Vec Rational selection.word.length)
    (coefficientTotal sumFactor amplitude : Rational) : Prop where
  /-- The fixed original gain is nonnegative. -/
  gainNonnegative : 0 ≤ gain
  /-- Every stored coefficient weight belongs to its exact original payload. -/
  coefficientWeights_eq : ∀ column, coefficientWeights column = weight.value (coefficients column)
  /-- The total is the ordered sum of the same coefficient cache. -/
  coefficientTotal_eq : coefficientTotal = sumFin (fun column => coefficientWeights column)
  /-- The factor belongs to precisely the original selected coordinate count. -/
  sumFactor_eq : sumFactor = (2 : Rational) ^ selection.word.length
  /-- The bound uses the same fixed coefficient weights and gain. -/
  amplitude_eq : amplitude = sumFactor * gain * coefficientTotal

set_option genInjectivity false in
/-- Pre-observation coefficient weight cache and physical amplitude bound for a selected combination. -/
structure Weights [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}
    (selection : Word.Selection bank) (weight : Weight K) (gain : Rational)
    (coefficients : Vec K selection.word.length) where
  /-- The same original coefficients' source weights, each computed once. -/
  coefficientWeights : Vec Rational selection.word.length
  /-- The retained total of the actual original coefficient weights. -/
  coefficientTotal : Rational
  /-- The fixed finite squared-triangle factor on the original selected length. -/
  sumFactor : Rational
  /-- The original gain and retained coefficient total supply a physical model bound. -/
  amplitude : Rational
  /-- Nonnegativity and defining equalities for the cached coefficient weights and amplitude. -/
  laws : WeightsLaws selection weight gain coefficients coefficientWeights coefficientTotal sumFactor amplitude

constructive_injectivity Weights

namespace Weights

variable {selection : Word.Selection bank} {weight : Weight K} {gain : Rational}
variable {coefficients : Vec K selection.word.length}

/-- The fixed original gain is nonnegative. -/
theorem gainNonnegative (weights : Weights selection weight gain coefficients) : 0 ≤ gain :=
  weights.laws.gainNonnegative

/-- Every stored coefficient weight belongs to its exact original payload. -/
theorem coefficientWeights_eq (weights : Weights selection weight gain coefficients)
    (column : Fin selection.word.length) :
    weights.coefficientWeights column = weight.value (coefficients column) :=
  weights.laws.coefficientWeights_eq column

/-- The total is the ordered sum of the same coefficient cache. -/
theorem coefficientTotal_eq (weights : Weights selection weight gain coefficients) :
    weights.coefficientTotal = sumFin (fun column => weights.coefficientWeights column) :=
  weights.laws.coefficientTotal_eq

/-- The factor belongs to precisely the original selected coordinate count. -/
theorem sumFactor_eq (weights : Weights selection weight gain coefficients) :
    weights.sumFactor = (2 : Rational) ^ selection.word.length :=
  weights.laws.sumFactor_eq

/-- The bound uses the same fixed coefficient weights and gain. -/
theorem amplitude_eq (weights : Weights selection weight gain coefficients) :
    weights.amplitude = weights.sumFactor * gain * weights.coefficientTotal :=
  weights.laws.amplitude_eq

end Weights

set_option genInjectivity false in
/-- Positivity, ceiling-bound, and defining-equality laws for a synchronized inside-mode `Window`. -/
structure WindowLaws [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}
    (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (ceilings : Vec Rational bank.blocks.length) (amplitude epsilon modeWidth modeTarget : Rational)
    (thresholds : Thresholds selection occurrences ceilings modeTarget) (start : Nat) : Prop where
  /-- The actual requested combination quadrance is strictly positive. -/
  epsilonPositive : 0 < epsilon
  /-- Each selected original-block ceiling is nonnegative. -/
  ceilingsNonnegative : ∀ original, selection.labels original = true → 0 ≤ ceilings original
  /-- Each selected original-block ceiling is strictly below one. -/
  ceilingsInside : ∀ original, selection.labels original = true → ceilings original < 1
  /-- The same original sufficient width pays one quarter of the requested combination bound. -/
  modeWidth_eq : modeWidth = SmallWidth.shrinkingWidth amplitude (epsilon / 4)
  /-- The per-mode target is the square of that same retained width. -/
  modeTarget_eq : modeTarget = modeWidth ^ 2
  /-- The same computed per-mode target is strictly positive. -/
  modeTargetPositive : 0 < modeTarget
  /-- The thresholds retain the exact original automatic construction. -/
  thresholds_eq : thresholds = DependentVector.ofFn (fun column => Inside.prepare
    (ceilings (Selected.original selection column))
    (ceilingsNonnegative _ (selection.accepted column)) (ceilingsInside _ (selection.accepted column))
    (occurrences.orders column) modeTarget modeTargetPositive)
  /-- The common start is the finite maximum of those same retained thresholds. -/
  start_eq : start = thresholds.maximum (fun _ retained => retained.index)

set_option genInjectivity false in
/-- Per-mode decay target and synchronized finite starting index across all selected inside modes. -/
structure Window [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}
    (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (ceilings : Vec Rational bank.blocks.length) (amplitude epsilon : Rational) where
  /-- The retained positive shrinking width for each Gaussian mode. -/
  modeWidth : Rational
  /-- The actual per-mode squared target, before choosing any reading. -/
  modeTarget : Rational
  /-- All original inside thresholds, materialized once at their original occurrence orders. -/
  thresholds : Thresholds selection occurrences ceilings modeTarget
  /-- The once-computed common start for every selected weighted mode. -/
  start : Nat
  /-- Positivity, ceiling-bound, and defining-equality laws for the synchronized decay window. -/
  laws : WindowLaws selection occurrences ceilings amplitude epsilon modeWidth modeTarget thresholds start

constructive_injectivity Window

namespace Window

variable {selection : Word.Selection bank} {occurrences : Occurrences selection.word}
variable {ceilings : Vec Rational bank.blocks.length} {amplitude epsilon : Rational}

/-- The actual requested combination quadrance is strictly positive. -/
theorem epsilonPositive (window : Window selection occurrences ceilings amplitude epsilon) : 0 < epsilon :=
  window.laws.epsilonPositive

/-- Each selected original-block ceiling is nonnegative. -/
theorem ceilingsNonnegative (window : Window selection occurrences ceilings amplitude epsilon)
    (original : Fin bank.blocks.length) (accepted : selection.labels original = true) :
    0 ≤ ceilings original :=
  window.laws.ceilingsNonnegative original accepted

/-- Each selected original-block ceiling is strictly below one. -/
theorem ceilingsInside (window : Window selection occurrences ceilings amplitude epsilon)
    (original : Fin bank.blocks.length) (accepted : selection.labels original = true) :
    ceilings original < 1 :=
  window.laws.ceilingsInside original accepted

/-- The same original sufficient width pays one quarter of the requested combination bound. -/
theorem modeWidth_eq (window : Window selection occurrences ceilings amplitude epsilon) :
    window.modeWidth = SmallWidth.shrinkingWidth amplitude (epsilon / 4) :=
  window.laws.modeWidth_eq

/-- The per-mode target is the square of that same retained width. -/
theorem modeTarget_eq (window : Window selection occurrences ceilings amplitude epsilon) :
    window.modeTarget = window.modeWidth ^ 2 :=
  window.laws.modeTarget_eq

/-- The same computed per-mode target is strictly positive. -/
theorem modeTargetPositive (window : Window selection occurrences ceilings amplitude epsilon) :
    0 < window.modeTarget :=
  window.laws.modeTargetPositive

/-- The thresholds retain the exact original automatic construction. -/
theorem thresholds_eq (window : Window selection occurrences ceilings amplitude epsilon) :
    window.thresholds = DependentVector.ofFn (fun column => Inside.prepare
      (ceilings (Selected.original selection column))
      (window.ceilingsNonnegative _ (selection.accepted column))
      (window.ceilingsInside _ (selection.accepted column))
      (occurrences.orders column) window.modeTarget window.modeTargetPositive) :=
  window.laws.thresholds_eq

/-- The common start is the finite maximum of those same retained thresholds. -/
theorem start_eq (window : Window selection occurrences ceilings amplitude epsilon) :
    window.start = window.thresholds.maximum (fun _ retained => retained.index) :=
  window.laws.start_eq

end Window

set_option genInjectivity false in
/-- Defining equalities for common-window weighted-mode discrepancy tables and endpoint tolerance. -/
structure ErrorsLaws (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (weight : Weight K) (gain : Rational) (gainNonnegative : 0 ≤ gain)
    (coefficientWeights : Vec Rational selection.word.length) (sumFactor epsilon : Rational)
    (start count : Nat)
    (columns : Columns selection occurrences weight gain coefficientWeights start count)
    (errorTotal errorWidth tolerance : Rational) : Prop where
  /-- Every original error table is prepared on the same retained common horizon. -/
  columns_eq : columns = DependentVector.ofFn (fun column => Column.prepare weight
    (bank.block (Selected.original selection column)).point gain gainNonnegative (occurrences.orders column)
    (coefficientWeights column) start count)
  /-- The total reads only the same retained column totals and finite sum factor. -/
  errorTotal_eq : errorTotal = sumFactor * sumFin (fun column => (columns.get column).total)
  /-- The error width pays one quarter of the same requested combination bound. -/
  errorWidth_eq : errorWidth = SmallWidth.shrinkingWidth errorTotal (epsilon / 4)
  /-- The endpoint tolerance uses the same retained sufficient error width. -/
  tolerance_eq : tolerance = errorWidth ^ 2

set_option genInjectivity false in
/-- Common-window weighted-mode discrepancy tables and endpoint multiplication-error tolerance. -/
structure Errors [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}
    (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (weight : Weight K) (gain : Rational) (gainNonnegative : 0 ≤ gain)
    (coefficientWeights : Vec Rational selection.word.length) (sumFactor epsilon : Rational)
    (start count : Nat) where
  /-- The retained original common-window weighted-mode error tables. -/
  columns : Columns selection occurrences weight gain coefficientWeights start count
  /-- The once-computed total original weighted discrepancy coefficient over all common coordinates. -/
  errorTotal : Rational
  /-- The original shrinking width for the common endpoint multiplication error. -/
  errorWidth : Rational
  /-- The positive sufficient common endpoint multiplication-error tolerance. -/
  tolerance : Rational
  /-- Defining equalities for the cached column tables, discrepancy total, error width, and tolerance. -/
  laws : ErrorsLaws selection occurrences weight gain gainNonnegative coefficientWeights sumFactor epsilon
    start count columns errorTotal errorWidth tolerance

constructive_injectivity Errors

namespace Errors

variable {selection : Word.Selection bank} {occurrences : Occurrences selection.word}
variable {weight : Weight K} {gain : Rational} {gainNonnegative : 0 ≤ gain}
variable {coefficientWeights : Vec Rational selection.word.length} {sumFactor epsilon : Rational}
variable {start count : Nat}

/-- Every original error table is prepared on the same retained common horizon. -/
theorem columns_eq (errors : Errors selection occurrences weight gain gainNonnegative
    coefficientWeights sumFactor epsilon start count) :
    errors.columns = DependentVector.ofFn (fun column => Column.prepare weight
      (bank.block (Selected.original selection column)).point gain gainNonnegative (occurrences.orders column)
      (coefficientWeights column) start count) :=
  errors.laws.columns_eq

/-- The total reads only the same retained column totals and finite sum factor. -/
theorem errorTotal_eq (errors : Errors selection occurrences weight gain gainNonnegative
    coefficientWeights sumFactor epsilon start count) :
    errors.errorTotal = sumFactor * sumFin (fun column => (errors.columns.get column).total) :=
  errors.laws.errorTotal_eq

/-- The error width pays one quarter of the same requested combination bound. -/
theorem errorWidth_eq (errors : Errors selection occurrences weight gain gainNonnegative
    coefficientWeights sumFactor epsilon start count) :
    errors.errorWidth = SmallWidth.shrinkingWidth errors.errorTotal (epsilon / 4) :=
  errors.laws.errorWidth_eq

/-- The endpoint tolerance uses the same retained sufficient error width. -/
theorem tolerance_eq (errors : Errors selection occurrences weight gain gainNonnegative
    coefficientWeights sumFactor epsilon start count) :
    errors.tolerance = errors.errorWidth ^ 2 :=
  errors.laws.tolerance_eq

end Errors

end Combination

set_option genInjectivity false in
/-- A source-fixed synchronized window and paid error request for an actual selected formal combination.

The selection, occurrence orders and original coefficient vector are retained
as indices. One finite maximum synchronizes all original inside thresholds;
one complete table of weighted-mode errors then supplies the common positive
endpoint tolerance. The construction neither chooses observations nor infers
physical nonvanishing from a nonzero formal coefficient.
-/
structure Combination [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}
    (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (weight : Weight K) (gain : Rational) (ceilings : Vec Rational bank.blocks.length)
    (coefficients : Vec K selection.word.length) (epsilon : Rational) (count : Nat) where
  /-- Source coefficient weights, finite sum factor, and physical amplitude bound. -/
  weights : Combination.Weights selection weight gain coefficients
  /-- Per-mode decay target, inside thresholds, and synchronized starting index. -/
  window : Combination.Window selection occurrences ceilings weights.amplitude epsilon
  /-- Common-window weighted-mode error tables and positive endpoint multiplication tolerance. -/
  errors : Combination.Errors selection occurrences weight gain weights.gainNonnegative
    weights.coefficientWeights weights.sumFactor epsilon window.start count

constructive_injectivity Combination

namespace Combination

variable [DecidableEq K] {polynomial : DensePolynomial K} {bank : Bank polynomial}

/-- Prepare a common finite decay window and every weighted error coefficient before selecting observations. -/
@[expose] def prepare (selection : Word.Selection bank) (occurrences : Occurrences selection.word)
    (weight : Weight K) (gain : Rational) (gainNonnegative : 0 ≤ gain)
    (ceilings : Vec Rational bank.blocks.length)
    (ceilingsNonnegative : ∀ original, selection.labels original = true → 0 ≤ ceilings original)
    (ceilingsInside : ∀ original, selection.labels original = true → ceilings original < 1)
    (coefficients : Vec K selection.word.length) (epsilon : Rational) (epsilonPositive : 0 < epsilon) (count : Nat) :
    Combination selection occurrences weight gain ceilings coefficients epsilon count :=
  let coefficientWeights := vectorOfFn (fun column => weight.value (coefficients column))
  let coefficientTotal := sumFin (fun column => coefficientWeights column)
  let sumFactor := (2 : Rational) ^ selection.word.length
  let amplitude := sumFactor * gain * coefficientTotal
  let modeWidth := SmallWidth.shrinkingWidth amplitude (epsilon / 4)
  let modeTarget := modeWidth ^ 2
  have amplitudeNonnegative : 0 ≤ amplitude := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide) _) gainNonnegative)
    (weight_sum_nonnegative _ fun column => (vectorOfFn_apply _ column).symm ▸ weight.nonnegative _)
  have modeTargetPositive := Arithmetic.pow_pos_direct
    (SmallWidth.shrinkingWidth_pos amplitudeNonnegative
      (Field.div_pos_direct epsilonPositive (by decide : (0 : Rational) < 4))) 2
  let thresholds := DependentVector.ofFn (fun column => Inside.prepare
    (ceilings (Selected.original selection column))
    (ceilingsNonnegative _ (selection.accepted column)) (ceilingsInside _ (selection.accepted column))
    (occurrences.orders column) modeTarget modeTargetPositive)
  let start := thresholds.maximum (fun _ retained => retained.index)
  let columns := DependentVector.ofFn (fun column => Column.prepare weight
    (bank.block (Selected.original selection column)).point gain gainNonnegative (occurrences.orders column)
    (coefficientWeights column) start count)
  let errorTotal := sumFactor * sumFin (fun column => (columns.get column).total)
  let errorWidth := SmallWidth.shrinkingWidth errorTotal (epsilon / 4)
  let tolerance := errorWidth ^ 2
  { weights :=
      { coefficientWeights, coefficientTotal, sumFactor, amplitude
        laws := by
          exact
            { gainNonnegative
              coefficientWeights_eq := fun column => vectorOfFn_apply _ column
              coefficientTotal_eq := rfl
              sumFactor_eq := rfl
              amplitude_eq := rfl } }
    window :=
      { modeWidth, modeTarget, thresholds, start
        laws := by
          exact
            { epsilonPositive, ceilingsNonnegative, ceilingsInside
              modeWidth_eq := rfl
              modeTarget_eq := rfl
              modeTargetPositive
              thresholds_eq := rfl
              start_eq := rfl } }
    errors :=
      { columns, errorTotal, errorWidth, tolerance
        laws := by
          exact
            { columns_eq := rfl
              errorTotal_eq := rfl
              errorWidth_eq := rfl
              tolerance_eq := rfl } } }

variable {selection : Word.Selection bank} {occurrences : Occurrences selection.word}
variable {weight : Weight K} {gain : Rational} {ceilings : Vec Rational bank.blocks.length}
variable {coefficients : Vec K selection.word.length} {epsilon : Rational} {count : Nat}

/-- Each stored original coefficient weight is nonnegative. -/
theorem coefficientWeight_nonnegative
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    (column : Fin selection.word.length) : 0 ≤ retained.weights.coefficientWeights column :=
  (retained.weights.coefficientWeights_eq column).symm ▸ weight.nonnegative _

/-- The same original coefficient total is nonnegative, including an empty selection. -/
theorem coefficientTotal_nonnegative
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count) :
    0 ≤ retained.weights.coefficientTotal := by
  rewrite [retained.weights.coefficientTotal_eq]
  exact weight_sum_nonnegative _ retained.coefficientWeight_nonnegative

/-- The original finite sum factor is positive, including an empty selection. -/
theorem sumFactor_positive
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count) :
    0 < retained.weights.sumFactor := by
  rewrite [retained.weights.sumFactor_eq]
  exact Arithmetic.pow_pos_direct (by decide) _

/-- The same fixed physical coefficient bound is nonnegative. -/
theorem amplitude_nonnegative
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count) :
    0 ≤ retained.weights.amplitude := by
  rewrite [retained.weights.amplitude_eq]
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct retained.sumFactor_positive.le retained.weights.gainNonnegative)
    retained.coefficientTotal_nonnegative

/-- The common original Gaussian mode target is strictly positive. -/
theorem modeTarget_positive
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count) :
    0 < retained.window.modeTarget := by
  rewrite [retained.window.modeTarget_eq, retained.window.modeWidth_eq]
  exact Arithmetic.pow_pos_direct (SmallWidth.shrinkingWidth_pos retained.amplitude_nonnegative
    (Field.div_pos_direct retained.window.epsilonPositive (by decide))) 2

/-- Every retained original inside threshold is below the same computed common start. -/
theorem threshold_le_start
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    (column : Fin selection.word.length) : (retained.window.thresholds.get column).index ≤ retained.window.start := by
  rewrite [retained.window.start_eq]
  exact DependentVector.get_le_maximum (fun _ retained => retained.index) retained.window.thresholds column

/-- The same original retained finite total of weighted discrepancies is nonnegative. -/
theorem errorTotal_nonnegative
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count) :
    0 ≤ retained.errors.errorTotal := by
  rewrite [retained.errors.errorTotal_eq]
  exact Arithmetic.mul_nonneg_direct retained.sumFactor_positive.le
    (weight_sum_nonnegative _ fun column =>
      (retained.errors.columns.get column).total_nonnegative (retained.coefficientWeight_nonnegative column))

/-- The single computed endpoint tolerance is strictly positive before observing a reading. -/
theorem tolerance_positive
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count) :
    0 < retained.errors.tolerance := by
  rewrite [retained.errors.tolerance_eq, retained.errors.errorWidth_eq]
  exact Arithmetic.pow_pos_direct (SmallWidth.shrinkingWidth_pos retained.errorTotal_nonnegative
    (Field.div_pos_direct retained.window.epsilonPositive (by decide))) 2

/-- Read the original formal combination at one coordinate of its actual common window. -/
@[expose] def value
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    (offset : Fin count) : K :=
  sumFin (fun column => coefficients column * entry (bank.block (Selected.original selection column)).point
    (occurrences.orders column) (retained.window.start + offset.val))

/-- Each synchronized value is the same weighted sum of original finite mode-window coordinates. -/
theorem value_eq_windows
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    (offset : Fin count) :
    retained.value offset = sumFin (fun column => coefficients column *
      Mode.window (bank.block (Selected.original selection column)).point (occurrences.orders column)
        (retained.window.start + count) (index retained.window.start offset)) := by
  exact sumFin_congr fun column => congrArg (fun value => coefficients column * value)
    (window_at (bank.block (Selected.original selection column)).point (occurrences.orders column)
      (retained.window.start + count) (index retained.window.start offset)).symm

/-- The actual Gaussian model uses the same coefficient readings, root readings and synchronized indices. -/
@[expose] def model
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) (offset : Fin count) : Canonical :=
  sumFin (fun column => reading.read (coefficients column) *
    entry (reading.read (bank.block (Selected.original selection column)).point)
      (occurrences.orders column) (retained.window.start + offset.val))

/-- The same reading's actual common-window discrepancy pays the original cached total. -/
theorem discrepancy_bound
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) (gain_eq : reading.gain = gain)
    (offset : Fin count) :
    Norm.Basic.normSq (reading.read (retained.value offset) - retained.model reading offset) ≤
      reading.error * retained.errors.errorTotal := by
  have bounded := reading.sum_discrepancy_bound
    (fun column => coefficients column * entry (bank.block (Selected.original selection column)).point
      (occurrences.orders column) (retained.window.start + offset.val))
    (fun column => reading.read (coefficients column) *
      entry (reading.read (bank.block (Selected.original selection column)).point)
        (occurrences.orders column) (retained.window.start + offset.val))
    (fun column => (retained.errors.columns.get column).total)
    (fun column => ((retained.errors.columns.get column).bound (coefficients column)
      (retained.weights.coefficientWeights_eq column) reading gain_eq offset).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          ((retained.errors.columns.get column).coefficient_le_total
            (retained.coefficientWeight_nonnegative column) offset) reading.errorNonnegative))
  exact bounded.trans_eq (congrArg (reading.error * ·)
    ((congrArg (· * sumFin fun column => (retained.errors.columns.get column).total)
      retained.weights.sumFactor_eq.symm).trans retained.errors.errorTotal_eq.symm))

/-- Each actual original Gaussian mode is small at every coordinate of the same common window. -/
theorem mode_bound
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar)
    (pointBounds : ∀ column, Norm.Basic.normSq
      (reading.read (bank.block (Selected.original selection column)).point) ≤
        ceilings (Selected.original selection column))
    (column : Fin selection.word.length) (offset : Fin count) :
    Norm.Basic.normSq (entry (reading.read (bank.block (Selected.original selection column)).point)
      (occurrences.orders column) (retained.window.start + offset.val)) ≤ retained.window.modeTarget :=
  (retained.window.thresholds.get column).bound _ (pointBounds column) _
    ((retained.threshold_le_start column).trans (Nat.le_add_right _ _))

/-- Actual coefficient readings and the original synchronized modes pay the retained physical bound. -/
theorem model_bound
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) (gain_eq : reading.gain = gain)
    (pointBounds : ∀ column, Norm.Basic.normSq
      (reading.read (bank.block (Selected.original selection column)).point) ≤
        ceilings (Selected.original selection column)) (offset : Fin count) :
    Norm.Basic.normSq (retained.model reading offset) ≤ retained.weights.amplitude * retained.window.modeTarget := by
  have bounded := Norm.normSq_sumFin_mul_le
    (fun column => reading.read (coefficients column))
    (fun column => entry (reading.read (bank.block (Selected.original selection column)).point)
      (occurrences.orders column) (retained.window.start + offset.val))
    (fun column => gain * retained.weights.coefficientWeights column) (fun _ => retained.window.modeTarget)
    (fun column => (reading.gainBound (coefficients column)).trans_eq (by
      rewrite [gain_eq, retained.weights.coefficientWeights_eq]; rfl))
    (retained.mode_bound reading pointBounds · offset)
  rewrite [sumFin_mul_right, sumFin_mul_left] at bounded
  have ampEq : 2 ^ selection.word.length * (gain * sumFin retained.weights.coefficientWeights) =
      retained.weights.amplitude := by
    rewrite [retained.weights.amplitude_eq, retained.weights.coefficientTotal_eq, retained.weights.sumFactor_eq]
    ring1
  exact bounded.trans_eq (by
    calc
      2 ^ selection.word.length * (gain * sumFin retained.weights.coefficientWeights * retained.window.modeTarget) =
          (2 ^ selection.word.length * (gain * sumFin retained.weights.coefficientWeights)) *
            retained.window.modeTarget := by ring1
      _ = retained.weights.amplitude * retained.window.modeTarget := congrArg (· * _) ampEq)

/-- A paid same model reads the actual formal combination below its positive request on every common-window coordinate.

Both source-product discrepancy and Gaussian binomial decay are paid from the
retained pre-observation data. All columns share the same finite start and
window; formal coefficient nonvanishing is neither used nor inferred.
-/
theorem window_lt
    (retained : Combination selection occurrences weight gain ceilings coefficients epsilon count)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) (gain_eq : reading.gain = gain)
    (paid : reading.error ≤ retained.errors.tolerance)
    (pointBounds : ∀ column, Norm.Basic.normSq
      (reading.read (bank.block (Selected.original selection column)).point) ≤
        ceilings (Selected.original selection column)) (offset : Fin count) :
    Norm.Basic.normSq (reading.read (retained.value offset)) < epsilon := by
  have quarterPositive := Field.div_pos_direct retained.window.epsilonPositive (by decide : (0 : Rational) < 4)
  have discrepancy := (retained.discrepancy_bound reading gain_eq offset).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct paid retained.errorTotal_nonnegative)
  have errorSmall := SmallWidth.coefficient_mul_shrinkingWidth_sq_lt retained.errorTotal_nonnegative quarterPositive
  rewrite [← retained.errors.errorWidth_eq, ← retained.errors.tolerance_eq] at errorSmall
  have discrepancySmall := discrepancy.trans_lt ((Fraction.Field.mul_comm _ _).trans_lt errorSmall)
  have modelSmall := (retained.model_bound reading gain_eq pointBounds offset).trans_lt (by
    have bound := SmallWidth.coefficient_mul_shrinkingWidth_sq_lt retained.amplitude_nonnegative quarterPositive
    rewrite [← retained.window.modeWidth_eq, ← retained.window.modeTarget_eq] at bound
    exact bound)
  have identity : reading.read (retained.value offset) =
      (reading.read (retained.value offset) - retained.model reading offset) + retained.model reading offset := by ring1
  have sumSmall := Arithmetic.add_lt_add_right_direct discrepancySmall
    (Norm.Basic.normSq (retained.model reading offset))
  have modelSumSmall := Arithmetic.add_lt_add_left_direct modelSmall (epsilon / 4)
  have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2)
    (sumSmall.trans modelSumSmall)
  rewrite [identity]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans_lt (scaled.trans_eq (by
    calc
      _ = (epsilon / 4) * 4 := by ring1
      _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)))

end Combination
end Purelib.Polynomial.Recurrence.Mode.Reading

end
