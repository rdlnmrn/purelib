module

public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Map
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Integration.Program.Comparison

/-!
# Finite source discrepancies from actual per-occurrence admissions

Every original occurrence retains both programs, coefficients and allowances.
The original Gaussian sum inequality pays the same stage samples by the sum
of their actual heterogeneous coefficient and source budgets. Mesh refinement
and source sampling remain separate indices in geometric applications.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program
open Purelib.Riemann.Periods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric

/-- Genuine per-occurrence coefficient bounds pay the two actual ordered source sample sums.

Both supplied original programs and their whole-cell admissions remain
indexed by the same occurrence inventory. Its actual length and summed
per-occurrence budgets include every repeated position, without assuming
an integral, equality or output comparison.
-/
theorem sum_sample_le {Item : Type u} (items : List Item)
    (source target : Item → RefinementProgram) (first second : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (targetAdmitted : ∀ item ∈ items, (target item).Admits (second item)) (bound : Item → Rational)
    (coefficients : ∀ item ∈ items, ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (first item parameter - second item parameter) ≤ bound item) (stage : Nat) :
    Norm.Basic.normSq
      (Norm.Sum.Basic.gaussianSum (items.map (fun item => ((source item).model stage).integralSample)) -
        Norm.Sum.Basic.gaussianSum (items.map (fun item => ((target item).model stage).integralSample))) ≤
      (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
        4 * (quarterRadius (source item).errorScale stage +
          2 * (bound item + quarterRadius (target item).errorScale stage)))) := by
  apply Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum items
    (fun item => ((source item).model stage).integralSample)
    (fun item => ((target item).model stage).integralSample)
  intro item member
  exact (sourceAdmitted item member).coefficient_sample_le (targetAdmitted item member) (bound item)
    (coefficients item member) stage

/-- The actual summed source-model allowances split from the retained physical coefficient discrepancies. -/
private theorem sum_budgets {Item : Type u} (source target : Item → RefinementProgram)
    (bound : Item → Rational) (stage : Nat) : ∀ items : List Item,
    Squares.coordinateSum (items.map (fun item =>
      4 * (quarterRadius (source item).errorScale stage +
        2 * (bound item + quarterRadius (target item).errorScale stage)))) =
      quarterRadius (Squares.coordinateSum (items.map (fun item =>
        4 * ((source item).errorScale + 2 * (target item).errorScale)))) stage +
          8 * Squares.coordinateSum (items.map bound)
  | [] => by
      change (0 : Rational) = quarterRadius 0 stage + 8 * 0
      rewrite [quarterRadius_eq_mul_pow]
      ring1
  | item :: tail => by
      change 4 * (quarterRadius (source item).errorScale stage +
        2 * (bound item + quarterRadius (target item).errorScale stage)) +
        Squares.coordinateSum (tail.map (fun item =>
          4 * (quarterRadius (source item).errorScale stage +
            2 * (bound item + quarterRadius (target item).errorScale stage)))) =
        quarterRadius (4 * ((source item).errorScale + 2 * (target item).errorScale) +
          Squares.coordinateSum (tail.map (fun item =>
            4 * ((source item).errorScale + 2 * (target item).errorScale)))) stage +
          8 * (bound item + Squares.coordinateSum (tail.map bound))
      rewrite [sum_budgets source target bound stage tail,
        quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ stage = decay
      ring1

/-- The actual finite source sampling scale is nonnegative from the same original program error scales. -/
theorem sample_scale_nonnegative {Item : Type} (items : List Item)
    (source target : Item → RefinementProgram) :
    0 ≤ (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      4 * ((source item).errorScale + 2 * (target item).errorScale))) := by
  apply Fraction.Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  apply Squares.coordinateSum_map_nonnegative
  intro item _
  exact Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
    (Fraction.Order.Arithmetic.add_le_add_direct (source item).errorScale_nonneg
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) (target item).errorScale_nonneg))

/-- The same finite source discrepancy separates true geometric coefficient payment from source sampling error.

The source-stage term uses only the original programs' retained error
scales. The distinct physical term retains the actual per-occurrence
coefficient discrepancies and original count. No mesh depth is identified
with the independently supplied source sampling stage.
-/
theorem sum_sample_le_split {Item : Type u} (items : List Item)
    (source target : Item → RefinementProgram) (first second : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (targetAdmitted : ∀ item ∈ items, (target item).Admits (second item)) (bound : Item → Rational)
    (coefficients : ∀ item ∈ items, ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (first item parameter - second item parameter) ≤ bound item) (stage : Nat) :
    Norm.Basic.normSq
      (Norm.Sum.Basic.gaussianSum (items.map (fun item => ((source item).model stage).integralSample)) -
        Norm.Sum.Basic.gaussianSum (items.map (fun item => ((target item).model stage).integralSample))) ≤
      quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
        4 * ((source item).errorScale + 2 * (target item).errorScale)))) stage +
          8 * (items.length : Rational) * Squares.coordinateSum (items.map bound) := by
  apply (sum_sample_le items source target first second sourceAdmitted targetAdmitted bound coefficients stage).trans_eq
  rewrite [sum_budgets, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  generalize (1 / 4 : Rational) ^ stage = decay
  ring1

/-- Adopt both original geometric folds in the same genuine finite source discrepancy theorem.

The supplied folds keep their actual sample functions, error budgets and
controllers. Their erased original-fold equations identify only provenance;
the comparison comes from both whole-cell admissions and actual pointwise
coefficient bounds, with no desired output or integral equality as input.
-/
theorem geometric_sample_le {Item : Type} (items : List Item)
    (source target : Item → RefinementProgram) (first second : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (targetAdmitted : ∀ item ∈ items, (target item).Admits (second item)) (bound : Item → Rational)
    (coefficients : ∀ item ∈ items, ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (first item parameter - second item parameter) ≤ bound item)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (source_eq : sourceGeometric = geometricSum (items.map source))
    (target_eq : targetGeometric = geometricSum (items.map target)) (stage : Nat) :
    Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤
      quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
        4 * ((source item).errorScale + 2 * (target item).errorScale)))) stage +
          8 * (items.length : Rational) * Squares.coordinateSum (items.map bound) := by
  rewrite [source_eq, target_eq, geometricSum_sample_eq_gaussianSum, geometricSum_sample_eq_gaussianSum,
    Purelib.Data.List.Map.map_map, Purelib.Data.List.Map.map_map]
  exact sum_sample_le_split items source target first second sourceAdmitted targetAdmitted bound coefficients stage

/-- A common genuine physical discrepancy pays the original whole folds by count squared without changing source scales.

Both retained whole folds and every original program keep their identities.
Only the physical discrepancy is uniform; each source allowance remains its
actual heterogeneous retained error scale at the independent source stage.
-/
theorem geometric_sample_le_uniform {Item : Type} (items : List Item)
    (source target : Item → RefinementProgram) (first second : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (targetAdmitted : ∀ item ∈ items, (target item).Admits (second item)) (bound : Rational)
    (coefficients : ∀ item ∈ items, ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (first item parameter - second item parameter) ≤ bound)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (source_eq : sourceGeometric = geometricSum (items.map source))
    (target_eq : targetGeometric = geometricSum (items.map target)) (stage : Nat) :
    Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤
      quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
        4 * ((source item).errorScale + 2 * (target item).errorScale)))) stage +
          8 * (items.length : Rational) * ((items.length : Rational) * bound) := by
  apply (geometric_sample_le items source target first second sourceAdmitted targetAdmitted
    (fun _ => bound) coefficients sourceGeometric targetGeometric source_eq target_eq stage).trans_eq
  rewrite [Squares.coordinateSum_map_const]
  rfl

section AdditiveComparisons

open Purelib.Data.Rat.Fraction

/-- The actual ordered three-bank additive error scale, retaining repeated source occurrences.

This finite summary is computed from the same source, left and right
program allowances. Its occurrence count and heterogeneous budget sum
remain independent of the later observation-stage index.
-/
def additionScale {Item : Type} (items : List Item) (source left right : Item → RefinementProgram) : Rational :=
  (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
    4 * ((source item).errorScale + 2 * ((left item).errorScale + (right item).errorScale))))

/-- The same retained three-bank allowance summary is nonnegative. -/
theorem additionScale_nonnegative {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) : 0 ≤ additionScale items source left right := by
  exact Order.Arithmetic.mul_nonneg_direct
    (Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative _ _ (by
      intro item _
      exact Order.Arithmetic.mul_nonneg_direct (by decide)
        (Order.Arithmetic.add_le_add_direct (source item).errorScale_nonneg
          (Order.Arithmetic.mul_nonneg_direct (by decide)
            (Order.Arithmetic.add_le_add_direct
              (left item).errorScale_nonneg (right item).errorScale_nonneg)))))

/-- The same finite occurrence allowances share their original stage decay. -/
private theorem addition_decay {Item : Type} (items : List Item) (scale : Item → Rational) (stage : Nat) :
    Squares.coordinateSum (items.map (fun item => quarterRadius (scale item) stage)) =
      Squares.coordinateSum (items.map scale) * (1 / 4 : Rational) ^ stage := by
  induction items with
  | nil => change (0 : Rational) = 0 * _; ring1
  | cons head tail retained =>
      change quarterRadius (scale head) stage +
        Squares.coordinateSum (tail.map (fun item => quarterRadius (scale item) stage)) =
          (scale head + Squares.coordinateSum (tail.map scale)) * _
      rewrite [retained, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ stage = decay
      ring1

/-- Genuine three-bank additive admissions pay supplied whole geometric observations.

Each original occurrence retains all three programs, genuine admissions
and its true additive coefficient law. The same ordered supplied whole
streams are paid by their actual heterogeneous error scales; no auxiliary
program, source balance or comparison of outputs is assumed.
-/
theorem geometric_add_sample_le {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) (first second third : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (leftAdmitted : ∀ item ∈ items, (left item).Admits (second item))
    (rightAdmitted : ∀ item ∈ items, (right item).Admits (third item))
    (coefficients : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      first item time = second item time + third item time)
    (sourceGeometric leftGeometric rightGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (leftOriginal : leftGeometric = RefinementProgram.geometricSum (items.map left))
    (rightOriginal : rightGeometric = RefinementProgram.geometricSum (items.map right)) (stage : Nat) :
    Norm.Basic.normSq (sourceGeometric.sample stage -
      (leftGeometric.sample stage + rightGeometric.sample stage)) ≤
      quarterRadius (additionScale items source left right) stage := by
  change _ ≤ quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
    4 * ((source item).errorScale + 2 * ((left item).errorScale + (right item).errorScale))))) stage
  have paid := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum items
    (fun item => ((source item).model stage).integralSample)
    (fun item => ((left item).model stage).integralSample + ((right item).model stage).integralSample)
    (fun item => quarterRadius
      (4 * ((source item).errorScale + 2 * ((left item).errorScale + (right item).errorScale))) stage)
    (fun item member => (sourceAdmitted item member).add_sample_le (leftAdmitted item member)
      (rightAdmitted item member) (coefficients item member) stage)
  rewrite [sourceOriginal, leftOriginal, rightOriginal,
    RefinementProgram.geometricSum_sample_eq_gaussianSum,
    RefinementProgram.geometricSum_sample_eq_gaussianSum,
    RefinementProgram.geometricSum_sample_eq_gaussianSum,
    Purelib.Data.List.Map.map_map, Purelib.Data.List.Map.map_map, Purelib.Data.List.Map.map_map,
    Norm.Sum.Basic.gaussianSum_map_add]
  exact paid.trans_eq (by
    rewrite [addition_decay, quarterRadius_eq_mul_pow]
    exact (Purelib.Data.Rat.Fraction.Field.mul_assoc _ _ _).symm)

/-- Genuine additive admissions compare the three supplied original whole outputs.

All occurrences retain their actual programmes and coefficient admissions.
The actual additive coefficient law pays the three saved geometric folds;
completed source-to-geometric controllers are consumed directly. No head,
whole-output or geometric-fold factory runs, and no output sum is assumed.
-/
def outputSum_add_ofObservations {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) (first second third : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (leftAdmitted : ∀ item ∈ items, (left item).Admits (second item))
    (rightAdmitted : ∀ item ∈ items, (right item).Admits (third item))
    (coefficients : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      first item time = second item time + third item time)
    (sourceGeometric leftGeometric rightGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (leftOriginal : leftGeometric = RefinementProgram.geometricSum (items.map left))
    (rightOriginal : rightGeometric = RefinementProgram.geometricSum (items.map right))
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (leftComparison : Equivalence.NamedEquivalent leftOutput.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightOutput.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (payment : Rational) (paymentOriginal : payment = additionScale items source left right) :
    Equivalence.NamedEquivalent sourceOutput.name (CoherentNamed.add leftOutput rightOutput).name := by
  have paid (stage : Nat) : Norm.Basic.normSq (sourceGeometric.sample stage -
      (leftGeometric.sample stage + rightGeometric.sample stage)) ≤ quarterRadius payment stage := by
    rewrite [paymentOriginal]
    exact geometric_add_sample_le items source left right first second third
      sourceAdmitted leftAdmitted rightAdmitted coefficients
      sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal stage
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact additionScale_nonnegative items source left right
  let combined := leftGeometric.add rightGeometric
  let geometric := Comparison.geometricNamed_equivalent_of_samples_close
    sourceGeometric combined payment nonnegative paid
  let addition := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    leftOutput rightOutput leftGeometric rightGeometric leftComparison rightComparison
  exact (Equivalence.NamedEquivalent.refl sourceOutput.name).trans
    (sourceComparison.trans (geometric.trans addition.symm))

/-- The complete computing branch agrees before its implementation is made opaque. -/
private theorem outputSum_add_value {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) (first second third : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (leftAdmitted : ∀ item ∈ items, (left item).Admits (second item))
    (rightAdmitted : ∀ item ∈ items, (right item).Admits (third item))
    (coefficients : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      first item time = second item time + third item time)
    (sourceGeometric leftGeometric rightGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (leftOriginal : leftGeometric = RefinementProgram.geometricSum (items.map left))
    (rightOriginal : rightGeometric = RefinementProgram.geometricSum (items.map right))
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (leftComparison : Equivalence.NamedEquivalent leftOutput.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightOutput.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (payment : Rational) (paymentOriginal : payment = additionScale items source left right) :
    outputSum_add_ofObservations
      items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
      sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
      sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal = (by
  have paid (stage : Nat) : Norm.Basic.normSq (sourceGeometric.sample stage -
      (leftGeometric.sample stage + rightGeometric.sample stage)) ≤ quarterRadius payment stage := by
    rewrite [paymentOriginal]
    exact geometric_add_sample_le items source left right first second third
      sourceAdmitted leftAdmitted rightAdmitted coefficients
      sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal stage
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact additionScale_nonnegative items source left right
  let combined := leftGeometric.add rightGeometric
  let geometric := Comparison.geometricNamed_equivalent_of_samples_close
    sourceGeometric combined payment nonnegative paid
  let addition := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    leftOutput rightOutput leftGeometric rightGeometric leftComparison rightComparison
  exact (Equivalence.NamedEquivalent.refl sourceOutput.name).trans
    (sourceComparison.trans (geometric.trans addition.symm))
) := rfl

/-- The shared admitted-output constructor retains its complete computing comparison on all original inputs. -/
theorem outputSum_add_ofObservations_original {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) (first second third : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (leftAdmitted : ∀ item ∈ items, (left item).Admits (second item))
    (rightAdmitted : ∀ item ∈ items, (right item).Admits (third item))
    (coefficients : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      first item time = second item time + third item time)
    (sourceGeometric leftGeometric rightGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (leftOriginal : leftGeometric = RefinementProgram.geometricSum (items.map left))
    (rightOriginal : rightGeometric = RefinementProgram.geometricSum (items.map right))
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (leftComparison : Equivalence.NamedEquivalent leftOutput.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightOutput.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (payment : Rational) (paymentOriginal : payment = additionScale items source left right) :
    outputSum_add_ofObservations
      items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
      sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
      sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal = (by
  have paid (stage : Nat) : Norm.Basic.normSq (sourceGeometric.sample stage -
      (leftGeometric.sample stage + rightGeometric.sample stage)) ≤ quarterRadius payment stage := by
    rewrite [paymentOriginal]
    exact geometric_add_sample_le items source left right first second third
      sourceAdmitted leftAdmitted rightAdmitted coefficients
      sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal stage
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact additionScale_nonnegative items source left right
  let combined := leftGeometric.add rightGeometric
  let geometric := Comparison.geometricNamed_equivalent_of_samples_close
    sourceGeometric combined payment nonnegative paid
  let addition := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    leftOutput rightOutput leftGeometric rightGeometric leftComparison rightComparison
  exact (Equivalence.NamedEquivalent.refl sourceOutput.name).trans
    (sourceComparison.trans (geometric.trans addition.symm))
) := by
  exact outputSum_add_value
    items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
    sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
    sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal

/-- One half of the conjugate-sum projection preserves the additive finite source bound. -/
private theorem real_add_bound (source left right : Canonical) :
    Norm.Basic.normSq ((⟨1 / 2, 0⟩ : Canonical) * (source + Canonical.conj source) -
      ((⟨1 / 2, 0⟩ : Canonical) * (left + Canonical.conj left) +
        (⟨1 / 2, 0⟩ : Canonical) * (right + Canonical.conj right))) ≤
      Norm.Basic.normSq (source - (left + right)) := by
  let difference := source - (left + right)
  have projection : (⟨1 / 2, 0⟩ : Canonical) * (source + Canonical.conj source) -
      ((⟨1 / 2, 0⟩ : Canonical) * (left + Canonical.conj left) +
        (⟨1 / 2, 0⟩ : Canonical) * (right + Canonical.conj right)) = ⟨difference.re, 0⟩ := by
    apply Canonical.ext
    · change (1 / 2) * (source.re + source.re) - 0 * (source.im + -source.im) -
        ((1 / 2) * (left.re + left.re) - 0 * (left.im + -left.im) +
          ((1 / 2) * (right.re + right.re) - 0 * (right.im + -right.im))) =
            source.re - (left.re + right.re)
      calc
        _ = ((1 / 2 : Rational) * 2) * (source.re - (left.re + right.re)) := by ring1
        _ = _ := by
          rewrite [show (1 / 2 : Rational) * 2 = 1 by decide]
          ring1
    · change (1 / 2) * (source.im + -source.im) + 0 * (source.re + source.re) -
        ((1 / 2) * (left.im + -left.im) + 0 * (left.re + left.re) +
          ((1 / 2) * (right.im + -right.im) + 0 * (right.re + right.re))) = 0
      ring1
  rewrite [projection]
  change difference.re ^ 2 + (0 : Rational) ^ 2 ≤ difference.re ^ 2 + difference.im ^ 2
  calc
    _ = difference.re ^ 2 + 0 := by ring1
    _ ≤ _ := Order.Arithmetic.add_le_add_direct
      (Order.Basic.le_refl _) (Order.Arithmetic.sq_nonneg_direct _)

/-- Derive source addition and its exact half-trace reading on the same saved programme observations.

The three original whole outputs and completed controllers remain the first
component. The second compares supplied half-trace geometric and named
views, each with literal projection provenance. Genuine source admissions
pay both comparisons; the real projection retains the exact factor one
half and constructs no programme, head or whole geometric fold.
-/
def outputSum_real_add_ofObservations {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) (first second third : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (leftAdmitted : ∀ item ∈ items, (left item).Admits (second item))
    (rightAdmitted : ∀ item ∈ items, (right item).Admits (third item))
    (coefficients : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      first item time = second item time + third item time)
    (sourceGeometric leftGeometric rightGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (leftOriginal : leftGeometric = RefinementProgram.geometricSum (items.map left))
    (rightOriginal : rightGeometric = RefinementProgram.geometricSum (items.map right))
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (leftComparison : Equivalence.NamedEquivalent leftOutput.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightOutput.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (payment : Rational) (paymentOriginal : payment = additionScale items source left right)
    (sourceReal leftReal rightReal : GeometricApproximation)
    (sourceRealOriginal : sourceReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (sourceGeometric.add sourceGeometric.conj))
    (leftRealOriginal : leftReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (leftGeometric.add leftGeometric.conj))
    (rightRealOriginal : rightReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (rightGeometric.add rightGeometric.conj))
    (sourceName leftName rightName : CoherentNamed)
    (sourceNameOriginal : sourceName = PeriodMatrix.geometricNamed sourceReal)
    (leftNameOriginal : leftName = PeriodMatrix.geometricNamed leftReal)
    (rightNameOriginal : rightName = PeriodMatrix.geometricNamed rightReal) :
    Equivalence.NamedEquivalent sourceOutput.name (CoherentNamed.add leftOutput rightOutput).name ×
      Equivalence.NamedEquivalent sourceName.name (CoherentNamed.add leftName rightName).name := by
  let actual := outputSum_add_ofObservations items source left right first second third
    sourceAdmitted leftAdmitted rightAdmitted coefficients sourceGeometric leftGeometric rightGeometric
    sourceOriginal leftOriginal rightOriginal sourceOutput leftOutput rightOutput
    sourceComparison leftComparison rightComparison payment paymentOriginal
  have paid (stage : Nat) : Norm.Basic.normSq (sourceReal.sample stage -
      (leftReal.sample stage + rightReal.sample stage)) ≤ quarterRadius payment stage := by
    rewrite [sourceRealOriginal, leftRealOriginal, rightRealOriginal,
      GeometricApproximation.mul_sample, GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
      GeometricApproximation.add_sample, GeometricApproximation.add_sample, GeometricApproximation.add_sample,
      GeometricApproximation.conj_sample, GeometricApproximation.conj_sample, GeometricApproximation.conj_sample,
      paymentOriginal]
    exact (real_add_bound (sourceGeometric.sample stage) (leftGeometric.sample stage)
      (rightGeometric.sample stage)).trans (geometric_add_sample_le items source left right first second third
        sourceAdmitted leftAdmitted rightAdmitted coefficients sourceGeometric leftGeometric rightGeometric
        sourceOriginal leftOriginal rightOriginal stage)
  have nonnegative : 0 ≤ payment := paymentOriginal.symm ▸ additionScale_nonnegative items source left right
  have retain (output : CoherentNamed) (geometric : GeometricApproximation)
      (original : output = PeriodMatrix.geometricNamed geometric) :
      Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name :=
    Eq.ndrec (motive := fun target => Equivalence.NamedEquivalent output.name target.name)
      (Equivalence.NamedEquivalent.refl output.name) original
  let combined := leftReal.add rightReal
  let compared := Comparison.geometricNamed_equivalent_of_samples_close sourceReal combined payment nonnegative paid
  let addition := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    leftName rightName leftReal rightReal (retain leftName leftReal leftNameOriginal)
      (retain rightName rightReal rightNameOriginal)
  exact ⟨actual, (retain sourceName sourceReal sourceNameOriginal).trans (compared.trans addition.symm)⟩

/-- The first component is the same complete admitted source-addition constructor. -/
private theorem real_add_source {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) (first second third : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (leftAdmitted : ∀ item ∈ items, (left item).Admits (second item))
    (rightAdmitted : ∀ item ∈ items, (right item).Admits (third item))
    (coefficients : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      first item time = second item time + third item time)
    (sourceGeometric leftGeometric rightGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (leftOriginal : leftGeometric = RefinementProgram.geometricSum (items.map left))
    (rightOriginal : rightGeometric = RefinementProgram.geometricSum (items.map right))
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (leftComparison : Equivalence.NamedEquivalent leftOutput.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightOutput.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (payment : Rational) (paymentOriginal : payment = additionScale items source left right)
    (sourceReal leftReal rightReal : GeometricApproximation)
    (sourceRealOriginal : sourceReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (sourceGeometric.add sourceGeometric.conj))
    (leftRealOriginal : leftReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (leftGeometric.add leftGeometric.conj))
    (rightRealOriginal : rightReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (rightGeometric.add rightGeometric.conj))
    (sourceName leftName rightName : CoherentNamed)
    (sourceNameOriginal : sourceName = PeriodMatrix.geometricNamed sourceReal)
    (leftNameOriginal : leftName = PeriodMatrix.geometricNamed leftReal)
    (rightNameOriginal : rightName = PeriodMatrix.geometricNamed rightReal) :
    (outputSum_real_add_ofObservations
    items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
    sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
    sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal
    sourceReal leftReal rightReal sourceRealOriginal leftRealOriginal rightRealOriginal
    sourceName leftName rightName sourceNameOriginal leftNameOriginal rightNameOriginal).1 =
      outputSum_add_ofObservations
    items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
    sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
    sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal := rfl

/-- The half-trace pair retains the complete original source-addition comparison as its first component. -/
theorem outputSum_real_add_ofObservations_source {Item : Type} (items : List Item)
    (source left right : Item → RefinementProgram) (first second third : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (leftAdmitted : ∀ item ∈ items, (left item).Admits (second item))
    (rightAdmitted : ∀ item ∈ items, (right item).Admits (third item))
    (coefficients : ∀ item ∈ items, ∀ time, 0 ≤ time → time ≤ 1 →
      first item time = second item time + third item time)
    (sourceGeometric leftGeometric rightGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum (items.map source))
    (leftOriginal : leftGeometric = RefinementProgram.geometricSum (items.map left))
    (rightOriginal : rightGeometric = RefinementProgram.geometricSum (items.map right))
    (sourceOutput leftOutput rightOutput : CoherentNamed)
    (sourceComparison : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (leftComparison : Equivalence.NamedEquivalent leftOutput.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightOutput.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (payment : Rational) (paymentOriginal : payment = additionScale items source left right)
    (sourceReal leftReal rightReal : GeometricApproximation)
    (sourceRealOriginal : sourceReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (sourceGeometric.add sourceGeometric.conj))
    (leftRealOriginal : leftReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (leftGeometric.add leftGeometric.conj))
    (rightRealOriginal : rightReal = (GeometricApproximation.exact (⟨1 / 2, 0⟩ : Canonical)).mul
      (rightGeometric.add rightGeometric.conj))
    (sourceName leftName rightName : CoherentNamed)
    (sourceNameOriginal : sourceName = PeriodMatrix.geometricNamed sourceReal)
    (leftNameOriginal : leftName = PeriodMatrix.geometricNamed leftReal)
    (rightNameOriginal : rightName = PeriodMatrix.geometricNamed rightReal) :
    (outputSum_real_add_ofObservations
    items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
    sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
    sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal
    sourceReal leftReal rightReal sourceRealOriginal leftRealOriginal rightRealOriginal
    sourceName leftName rightName sourceNameOriginal leftNameOriginal rightNameOriginal).1 =
      outputSum_add_ofObservations
    items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
    sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
    sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal := by
  exact real_add_source
    items source left right first second third sourceAdmitted leftAdmitted rightAdmitted coefficients
    sourceGeometric leftGeometric rightGeometric sourceOriginal leftOriginal rightOriginal
    sourceOutput leftOutput rightOutput sourceComparison leftComparison rightComparison payment paymentOriginal
    sourceReal leftReal rightReal sourceRealOriginal leftRealOriginal rightRealOriginal
    sourceName leftName rightName sourceNameOriginal leftNameOriginal rightNameOriginal

end AdditiveComparisons

section SourceComparisons

open Fraction.Order

/-- Genuine finite coefficient payments compare both retained ordered source outputs at independent starts.

The original occurrence word retains repetitions and each supplied
programme's admission. Its actual count and heterogeneous coefficient
allowances pay the physical discrepancy. Separate source sampling and
the two completed same-programme controllers compare the saved whole
folds without rebuilding any programme, head, view or controller.
-/
def outputSum_comparison_ofObservations {Item : Type} (items : List Item)
    (source target : Item → RefinementProgram) (first second : Item → Rational → Canonical)
    (sourceAdmitted : ∀ item ∈ items, (source item).Admits (first item))
    (targetAdmitted : ∀ item ∈ items, (target item).Admits (second item)) (bound : Item → Rational)
    (coefficients : ∀ item ∈ items, ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (first item parameter - second item parameter) ≤ bound item)
    (sourceOutput targetOutput : CoherentNamed)
    (_sourceOutputOriginal : sourceOutput = outputSum (items.map source))
    (_targetOutputOriginal : targetOutput = outputSum (items.map target))
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOriginal : sourceGeometric = geometricSum (items.map source))
    (targetOriginal : targetGeometric = geometricSum (items.map target))
    (sourceMeaning : Equivalence.NamedEquivalent sourceOutput.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (targetMeaning : Equivalence.NamedEquivalent targetOutput.name
      (PeriodMatrix.geometricNamed targetGeometric).name)
    (epsilon : Rational) (positive : 0 < epsilon)
    (physicalPaid : 8 * (items.length : Rational) * Squares.coordinateSum (items.map bound) ≤ epsilon / 512)
    (sourceStart leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sourceOutput.name)
      (Name.Sampling.approximation targetOutput.name) leftStart rightStart epsilon := by
  let portion := epsilon / 512
  have divisorPositive : (0 : Rational) < 512 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)
  have portionPositive : 0 < portion := Field.div_pos_direct positive divisorPositive
  let sourceScale := (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
    4 * ((source item).errorScale + 2 * (target item).errorScale)))
  have sourceNonnegative : 0 ≤ sourceScale := sample_scale_nonnegative items source target
  let samplingScale := sourceScale + sourceGeometric.errorScale + targetGeometric.errorScale
  have sourceBound : sourceScale ≤ samplingScale :=
    (show sourceScale = sourceScale + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl sourceScale)
          sourceGeometric.errorScale_nonneg) targetGeometric.errorScale_nonneg)
  have firstBound : sourceGeometric.errorScale ≤ samplingScale :=
    (show sourceGeometric.errorScale = 0 + sourceGeometric.errorScale + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct sourceNonnegative (Basic.le_refl sourceGeometric.errorScale))
          targetGeometric.errorScale_nonneg)
  have lastBound : targetGeometric.errorScale ≤ samplingScale :=
    (show targetGeometric.errorScale = 0 + 0 + targetGeometric.errorScale by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct sourceNonnegative sourceGeometric.errorScale_nonneg)
          (Basic.le_refl targetGeometric.errorScale))
  let stage := Search.firstQuarterBelow samplingScale sourceStart portion
  have sampled := Search.firstQuarterBelow_accurate samplingScale (sourceNonnegative.trans sourceBound)
    sourceStart portion portionPositive
  have sourcePaid := (quarterRadius_scale_mono sourceBound stage).trans sampled.le
  have firstPaid := (quarterRadius_scale_mono firstBound stage).trans sampled.le
  have lastPaid := (quarterRadius_scale_mono lastBound stage).trans sampled.le
  have fixed : Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤
      2 * portion :=
    (geometric_sample_le items source target first second sourceAdmitted targetAdmitted bound coefficients
      sourceGeometric targetGeometric sourceOriginal targetOriginal stage).trans
        ((Arithmetic.add_le_add_direct sourcePaid physicalPaid).trans_eq (by ring1))
  let before := Equivalence.Equivalent.trans sourceMeaning
    (Equivalence.Equivalent.toNamed_sampling sourceGeometric.toApproximation)
  let after := (Equivalence.Equivalent.trans targetMeaning
    (Equivalence.Equivalent.toNamed_sampling targetGeometric.toApproximation)).symm
  let left := before.compare leftStart stage portion portionPositive
  let right := after.compare stage rightStart portion portionPositive
  refine ⟨left.leftIndex, right.rightIndex, left.left_ge, right.right_ge, ?_⟩
  intro leftLater rightLater leftOrder rightOrder
  have firstClose := left.close leftOrder (Nat.le_refl _)
  have lastClose := right.close (Nat.le_refl _) rightOrder
  have firstDrift := (sourceGeometric.later_close left.right_ge).trans firstPaid
  have lastDrift := (Norm.Bounds.normSq_sub_symm _ _).trans_le
    ((targetGeometric.later_close right.left_ge).trans lastPaid)
  have middle := Norm.Bounds.normSq_sub_le_weighted_sum
    (sourceGeometric.sample left.rightIndex) (sourceGeometric.sample stage) (targetGeometric.sample stage)
    (targetGeometric.sample right.leftIndex) portion (2 * portion) portion firstDrift fixed lastDrift
  have outer := Norm.Bounds.normSq_sub_le_weighted_sum
    ((Name.Sampling.approximation sourceOutput.name).sample leftLater)
    (sourceGeometric.sample left.rightIndex) (targetGeometric.sample right.leftIndex)
    ((Name.Sampling.approximation targetOutput.name).sample rightLater)
    portion (2 * (portion + 2 * (2 * portion + portion))) portion firstClose.le middle lastClose.le
  have margin := Arithmetic.mul_lt_mul_of_pos_right_direct
    (Fraction.Cast.Order.natCast_lt_direct (m := 62) (n := 512) (by decide)) portionPositive
  exact outer.trans_lt ((show 2 * (portion + 2 * (2 * (portion + 2 * (2 * portion + portion)) + portion)) =
      62 * portion by ring1).trans_lt (margin.trans_eq (by
        calc
          _ = (epsilon / 512) * 512 := by ring1
          _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ divisorPositive.ne')))

end SourceComparisons

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits
