module

public import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.Integration.Partition.Affine.Normalization
public import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Integration.Program.Gaussian.Admission.Restriction
public import Purelib.Geometry.Rectangle.Partition.Program
import Purelib.Data.Vector.Dependent
public import Purelib.Data.List.Bijection
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Tactic.Ring

/-!
# Admitted original turning programs on actual affine cuts

The original whole preparation and its same-differential restrictions supply
the genuine affine coefficient chains. Actual independently retained program
admissions then pay their finite samples and operational output addition.
Neither a turn reading nor an integral balance is supplied as evidence.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data
open Purelib.Data.List
open Purelib.Integration
open Purelib.Integration.Partition renaming Interval → SourceInterval
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List.Bijection (ListBijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {curve : RationalCurve} (prepared : Prepared curve 0 1) (parameter cut : Rational)

/-- The retained left restriction has its actual original affine tangent factor. -/
private theorem left_chain (time : Rational) :
    (prepared.restrict 0 cut).turningCoefficient parameter time =
      prepared.turningCoefficient parameter (cut * time) * (⟨cut, 0⟩ : Canonical) := by
  have original := prepared.turningCoefficient_restrict 0 cut parameter time
  rewrite [show (0 : Rational) + (1 - 0) * 0 = 0 by decide,
    show (0 : Rational) + (1 - 0) * cut = cut by ring1,
    show (0 : Rational) + (cut - 0) * time = cut * time by ring1,
    show cut - (0 : Rational) = cut by ring1] at original
  exact original

/-- The complementary retained restriction has its same original affine tangent factor. -/
private theorem right_chain (time : Rational) :
    (prepared.restrict cut 1).turningCoefficient parameter time =
      prepared.turningCoefficient parameter (cut + (1 - cut) * time) * (⟨1 - cut, 0⟩ : Canonical) := by
  have original := prepared.turningCoefficient_restrict cut 1 parameter time
  rewrite [show (0 : Rational) + (1 - 0) * cut = cut by ring1,
    show (0 : Rational) + (1 - 0) * 1 = 1 by decide] at original
  exact original

variable (lower : 0 ≤ cut) (upper : cut ≤ 1)
variable (source left right : RefinementProgram)
variable (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
variable (leftAdmitted : left.Admits ((prepared.restrict 0 cut).turningCoefficient parameter))
variable (rightAdmitted : right.Admits ((prepared.restrict cut 1).turningCoefficient parameter))

include sourceAdmitted leftAdmitted rightAdmitted lower upper

/-- Actual whole/partial original turning admissions derive the paid same-stage sample discrepancy at their cut. -/
theorem cut_sample_le (stage : Nat) :
    Data.Gaussian.Norm.Basic.normSq ((source.model stage).integralSample -
      ((left.model stage).integralSample + (right.model stage).integralSample)) ≤
        quarterRadius (8 * (2 * source.errorScale + left.errorScale + right.errorScale)) stage :=
  RefinementProgram.Admits.cut_sample_le sourceAdmitted leftAdmitted rightAdmitted cut lower upper
    (fun time _ _ => left_chain prepared parameter cut time)
    (fun time _ _ => right_chain prepared parameter cut time) stage

/-- The original independently admitted turning programs reassemble operationally through their genuine affine cut. -/
def cut_output_equivalent :
    Equivalence.NamedEquivalent source.output.name (CoherentNamed.add left.output right.output).name :=
  RefinementProgram.Admits.cut_output_equivalent sourceAdmitted leftAdmitted rightAdmitted cut lower upper
    (fun time _ _ => left_chain prepared parameter cut time)
    (fun time _ _ => right_chain prepared parameter cut time)

omit lower upper sourceAdmitted leftAdmitted rightAdmitted in
/-- Genuine original preparations and admissions bound the same-stage source discrepancy on an actual partition.

Both whole and piece preparations retain their original curve and actual
derivative caches. Their true affine coefficient chain feeds the original
exhaustive partition telescope, preserving every supplied program model
and its original finite allowance without a desired output balance.
-/
theorem partition_sample_le {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (parameter : Rational) {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (pieces : DependentVector (fun index : Fin partition.count =>
      Prepared curve (cells index).lower (cells index).upper))
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((pieces.get index).turningCoefficient parameter))
    (stage : Nat) :
    Data.Gaussian.Norm.Basic.normSq ((source.model stage).integralSample -
      (RefinementProgram.geometricSum (List.ofFn programs)).sample stage) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale source.errorScale (List.ofFn programs)) stage :=
  partition.admitted_sample_le cells original source (prepared.turningCoefficient parameter) sourceAdmitted programs
    (fun index => (admitted index).congr (by
      intro time _ _
      have chain := prepared.turningCoefficient_restrict (cells index).lower (cells index).upper parameter time
      rewrite [show (0 : Rational) + (1 - 0) * (cells index).lower = (cells index).lower by ring1,
        show (0 : Rational) + (1 - 0) * (cells index).upper = (cells index).upper by ring1] at chain
      exact ((pieces.get index).turningCoefficient_congr
        (prepared.restrict (cells index).lower (cells index).upper) rfl rfl rfl parameter time).trans chain)) stage

/-- Actual original preparations on one retained partition derive ordered output reassembly from their genuine tangents.

Both whole and piece preparations are supplied original caches. Their
original derivative equations derive each affine coefficient chain, while
the original partition walk provides its exhaustive endpoint telescope.
All actual head and whole observations remain supplied original caches.
The original whole and folded-piece outputs remain the comparison's indices.
-/
def partition_output_equivalent_ofObservations {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (parameter : Rational) {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (pieces : DependentVector (fun index : Fin partition.count =>
      Prepared curve (cells index).lower (cells index).upper))
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((pieces.get index).turningCoefficient parameter))
    (word : List RefinementProgram) (word_eq : word = List.ofFn programs)
    (heads : Fin partition.count → CoherentNamed)
    (heads_eq : ∀ index, heads index = (programs index).output)
    (first last : CoherentNamed) (first_eq : first = source.output)
    (last_eq : last = RefinementProgram.outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = source.geometric)
    (after_eq : after = RefinementProgram.geometricSum word) :
    Equivalence.NamedEquivalent first.name last.name :=
  partition.admitted_output_ofObservations cells original source (prepared.turningCoefficient parameter)
    sourceAdmitted programs
    (fun index => (admitted index).congr (by
      intro time _ _
      have chain := prepared.turningCoefficient_restrict (cells index).lower (cells index).upper parameter time
      rewrite [show (0 : Rational) + (1 - 0) * (cells index).lower = (cells index).lower by ring1,
        show (0 : Rational) + (1 - 0) * (cells index).upper = (cells index).upper by ring1] at chain
      exact ((pieces.get index).turningCoefficient_congr
        (prepared.restrict (cells index).lower (cells index).upper) rfl rfl rfl parameter time).trans chain))
    word word_eq heads heads_eq first last first_eq last_eq before after before_eq after_eq

/-- Construct the missing head and geometric observations for the original prepared-partition output contract.

Both whole and piece preparations are supplied original caches. Their
original derivative equations derive each affine coefficient chain, while
the original partition walk provides its exhaustive endpoint telescope.
The supplied whole and folded-piece output caches remain the comparison's
original indices.
-/
def partition_output_equivalent {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (parameter : Rational) {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (pieces : DependentVector (fun index : Fin partition.count =>
      Prepared curve (cells index).lower (cells index).upper))
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((pieces.get index).turningCoefficient parameter))
    (word : List RefinementProgram) (word_eq : word = List.ofFn programs)
    (first last : CoherentNamed) (first_eq : first = source.output)
    (last_eq : last = RefinementProgram.outputSum word) :
    Equivalence.NamedEquivalent first.name last.name :=
  prepared.partition_output_equivalent_ofObservations parameter partition cells original pieces source sourceAdmitted
    programs admitted word word_eq (fun index => (programs index).output) (fun _ => rfl)
    first last first_eq last_eq source.geometric (RefinementProgram.geometricSum word) rfl rfl

/-- Retain the supplied original whole-row and piece-row folds with their admission-derived comparison.

The whole row is the singleton occurrence of the supplied original source
program. The target word enumerates the actual exhaustive original
partition. The original source output, target heads and both whole geometric folds
are supplied observations. The genuine tangent/admission laws derive the
comparison without invoking their observation factories.
-/
def partition_compare_ofObservations {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (parameter : Rational) {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (pieces : DependentVector (fun index : Fin partition.count =>
      Prepared curve (cells index).lower (cells index).upper))
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((pieces.get index).turningCoefficient parameter))
    (word : List RefinementProgram) (word_eq : word = List.ofFn programs)
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output)
    (heads : Fin partition.count → CoherentNamed)
    (heads_eq : ∀ index, heads index = (programs index).output)
    (first last : CoherentNamed) (first_eq : first = RefinementProgram.outputSum [source])
    (last_eq : last = RefinementProgram.outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = source.geometric)
    (after_eq : after = RefinementProgram.geometricSum word) :
    RefinementProgram.OutputSumComparison [source] word :=
  have singleton_eq : first = CoherentNamed.add sourceOutput (CoherentNamed.Coherence.exact 0) := by
    cases first_eq
    cases sourceOutput_eq
    rfl
  let singleton := Eq.ndrec (motive := fun output : CoherentNamed =>
    Equivalence.NamedEquivalent output.name sourceOutput.name)
      (Arithmetic.Add.coherentAdd_zero_right sourceOutput) singleton_eq.symm
  let partitioned := prepared.partition_output_equivalent_ofObservations parameter partition cells original pieces
    source
    sourceAdmitted programs admitted word word_eq heads heads_eq sourceOutput last sourceOutput_eq last_eq
    before after before_eq after_eq
  RefinementProgram.OutputSumComparison.ofOutputs first last first_eq last_eq (singleton.trans partitioned)

/-- Construct the missing observations for the original prepared whole-row and piece-row contract.

The whole row is the singleton occurrence of the supplied original source
program. The target word enumerates the actual exhaustive original
partition. Both supplied output caches are adopted; the original tangent
and admission laws derive the comparison without folding either bank again.
-/
def partition_compare {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (parameter : Rational) {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (pieces : DependentVector (fun index : Fin partition.count =>
      Prepared curve (cells index).lower (cells index).upper))
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((pieces.get index).turningCoefficient parameter))
    (word : List RefinementProgram) (word_eq : word = List.ofFn programs)
    (first last : CoherentNamed) (first_eq : first = RefinementProgram.outputSum [source])
    (last_eq : last = RefinementProgram.outputSum word) :
    RefinementProgram.OutputSumComparison [source] word :=
  prepared.partition_compare_ofObservations parameter partition cells original pieces source sourceAdmitted
    programs admitted word word_eq source.output rfl (fun index => (programs index).output) (fun _ => rfl)
    first last first_eq last_eq source.geometric (RefinementProgram.geometricSum word) rfl rfl

section PartitionWords

omit lower upper sourceAdmitted leftAdmitted rightAdmitted

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The genuine finite payment for reassembling a displayed original ordered word of partitioned preparations. -/
def partitionWordScale {count : Nat} (whole : VectorData RefinementProgram count)
    (pieceWords : VectorData (List RefinementProgram) count) : List (Fin count) → Rational
  | [] => 0
  | edge :: remaining => 2 * (RefinementProgram.Admits.restrictionScale
      (whole edge).errorScale (pieceWords edge) + partitionWordScale whole pieceWords remaining)

/-- Each actual word payment is nonnegative by the genuine original program scales and retained occurrence order. -/
theorem partitionWordScale_nonnegative {count : Nat} (whole : VectorData RefinementProgram count)
    (pieceWords : VectorData (List RefinementProgram) count) :
    ∀ word, 0 ≤ partitionWordScale whole pieceWords word
  | [] => Order.Basic.le_refl _
  | edge :: remaining => Order.Arithmetic.mul_nonneg_direct (by decide)
      (by
        have actual := Order.Arithmetic.add_le_add_direct
          (RefinementProgram.Admits.restrictionScale_nonneg (whole edge).errorScale
            (whole edge).errorScale_nonneg (pieceWords edge))
          (partitionWordScale_nonnegative whole pieceWords remaining)
        exact (show (0 : Rational) = 0 + 0 by ring1).trans_le actual)

/-- A finite same-stage row telescope preserves every actual repeated word occurrence and its payment. -/
private theorem partition_word_sum_le {count : Nat} (whole : VectorData RefinementProgram count)
    (pieceWords : VectorData (List RefinementProgram) count) (before after : Fin count → Canonical)
    (stage : Nat) (paid : ∀ edge, Norm.Basic.normSq (before edge - after edge) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale (whole edge).errorScale (pieceWords edge)) stage) :
    ∀ word, Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum (word.map before) -
      Norm.Sum.Basic.gaussianSum (word.map after)) ≤
      quarterRadius (partitionWordScale whole pieceWords word) stage
  | [] => by
      change Norm.Basic.normSq (0 - 0) ≤ quarterRadius 0 stage
      rewrite [show (0 : Canonical) - 0 = 0 by ring1, Norm.Basic.normSq_zero, quarterRadius_eq_mul_pow]
      rewrite [Purelib.Data.Rat.Fraction.zero_mul]
      exact Order.Basic.le_refl _
  | edge :: remaining => by
      have tail := partition_word_sum_le whole pieceWords before after stage paid remaining
      have total := (Norm.Bounds.normSq_add_le_two (before edge - after edge)
        (Norm.Sum.Basic.gaussianSum (remaining.map before) -
          Norm.Sum.Basic.gaussianSum (remaining.map after))).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (Order.Arithmetic.add_le_add_direct (paid edge) tail)
          (by decide : (0 : Rational) ≤ 2))
      have split : before edge + Norm.Sum.Basic.gaussianSum (remaining.map before) -
          (after edge + Norm.Sum.Basic.gaussianSum (remaining.map after)) =
          (before edge - after edge) + (Norm.Sum.Basic.gaussianSum (remaining.map before) -
            Norm.Sum.Basic.gaussianSum (remaining.map after)) := by ring1
      change Norm.Basic.normSq (before edge + Norm.Sum.Basic.gaussianSum (remaining.map before) -
        (after edge + Norm.Sum.Basic.gaussianSum (remaining.map after))) ≤ _
      rewrite [split]
      exact total.trans_eq (by
        dsimp only [partitionWordScale]
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        generalize (1 / 4 : Rational) ^ stage = decay
        ring1)

/-- Genuine same-stage row payments compare both retained whole geometric words in the original occurrence order.

Each bound concerns the actual original whole program and its retained
piece-program word. The same finite sum branch preserves repeated and
signed path occurrences, adopts both supplied complete geometric folds,
and pays their sample discrepancy without constructing another row view,
whole fold, source program or observation.
-/
theorem partition_word_samples_le_ofBounds {count : Nat} (wholePrograms : VectorData RefinementProgram count)
    (pieceWords : VectorData (List RefinementProgram) count) (word : List (Fin count))
    (before after : GeometricApproximation)
    (before_original : before = RefinementProgram.geometricSum (word.map wholePrograms))
    (after_original : after = RefinementProgram.geometricSum (word.flatMap fun edge => pieceWords edge))
    (stage : Nat)
    (paid : ∀ edge, Norm.Basic.normSq (((wholePrograms edge).model stage).integralSample -
      (RefinementProgram.geometricSum (pieceWords edge)).sample stage) ≤
        quarterRadius (RefinementProgram.Admits.restrictionScale
          (wholePrograms edge).errorScale (pieceWords edge)) stage) :
    Norm.Basic.normSq (before.sample stage - after.sample stage) ≤
      quarterRadius (partitionWordScale wholePrograms pieceWords word) stage := by
  let first := fun edge => ((wholePrograms edge).model stage).integralSample
  let last := fun edge => (RefinementProgram.geometricSum (pieceWords edge)).sample stage
  have initial := (congrArg (fun value : GeometricApproximation => value.sample stage) before_original).trans
    (RefinementProgram.geometricSum_sample_eq_gaussianSum (word.map wholePrograms) stage)
  rewrite [Map.map_map] at initial
  have terminal := (congrArg (fun value : GeometricApproximation => value.sample stage) after_original).trans
    (RefinementProgram.geometricSum_sample_eq_gaussianSum (word.flatMap fun edge => pieceWords edge) stage)
  have grouped : Norm.Sum.Basic.gaussianSum
      ((word.flatMap fun edge => pieceWords edge).map (fun program => (program.model stage).integralSample)) =
      Norm.Sum.Basic.gaussianSum (word.map last) := by
    rewrite [Norm.Sum.Basic.gaussianSum_map_flatMap]
    apply congrArg Norm.Sum.Basic.gaussianSum
    apply Map.map_congr_left
    intro edge _
    exact (RefinementProgram.geometricSum_sample_eq_gaussianSum (pieceWords edge) stage).symm
  have actual := partition_word_sum_le wholePrograms pieceWords first last stage paid word
  change before.sample stage = Norm.Sum.Basic.gaussianSum (word.map first) at initial
  rewrite [← initial, ← terminal.trans grouped] at actual
  exact actual

/-- Compare both retained whole source words through genuine original row sample payments.

The exact source and piece program inventories retain every occurrence,
including repeats and signed geometric paths. Actual per-entry heads and
both supplied output/geometric folds feed the same original finite sum
branch. Its row payments concern the genuine original models; no desired
whole source relation, winding, Euler reading or new geometry owner is an
input. Only previously missing comparison controllers are constructed.
-/
def partition_word_compare_ofBounds {count : Nat} {Piece : Type}
    (wholePrograms : VectorData RefinementProgram count)
    (pieceWords : VectorData (List RefinementProgram) count) (word : List (Fin count))
    (piecePrograms : Piece → RefinementProgram) (occurrences : List Piece)
    (inventory : occurrences.map piecePrograms = word.flatMap fun edge => pieceWords edge)
    (sourceHeads : VectorData CoherentNamed count) (pieceHeads : Piece → CoherentNamed)
    (sourceHeads_original : ∀ edge, sourceHeads edge = (wholePrograms edge).output)
    (pieceHeads_original : ∀ occurrence, pieceHeads occurrence = (piecePrograms occurrence).output)
    (sourceOutput pieceOutput : CoherentNamed) (before after : GeometricApproximation)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum (word.map wholePrograms))
    (pieceOutput_original : pieceOutput = RefinementProgram.outputSum (occurrences.map piecePrograms))
    (before_original : before = RefinementProgram.geometricSum (word.map wholePrograms))
    (after_original : after = RefinementProgram.geometricSum (occurrences.map piecePrograms))
    (paid : ∀ stage edge, Norm.Basic.normSq (((wholePrograms edge).model stage).integralSample -
      (RefinementProgram.geometricSum (pieceWords edge)).sample stage) ≤
        quarterRadius (RefinementProgram.Admits.restrictionScale
          (wholePrograms edge).errorScale (pieceWords edge)) stage) :
    RefinementProgram.OutputSumComparison (word.map wholePrograms) (occurrences.map piecePrograms) :=
  let scale := partitionWordScale wholePrograms pieceWords word
  let first := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun edge => wholePrograms edge) (fun edge => sourceHeads edge) sourceHeads_original word
    sourceOutput before sourceOutput_original before_original
  let last := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    piecePrograms pieceHeads pieceHeads_original occurrences pieceOutput after pieceOutput_original after_original
  let middle := Comparison.geometricNamed_equivalent_of_samples_close before after scale
    (partitionWordScale_nonnegative wholePrograms pieceWords word) (fun stage =>
      partition_word_samples_le_ofBounds wholePrograms pieceWords word before after before_original
        (after_original.trans (congrArg RefinementProgram.geometricSum inventory)) stage (paid stage))
  RefinementProgram.OutputSumComparison.ofOutputs sourceOutput pieceOutput sourceOutput_original pieceOutput_original
    (first.trans (middle.trans last.symm))

variable {count : Nat} (curves : VectorData RationalCurve count)
  (cuts : Fin count → List Rational)
  (partitions : DependentVector fun edge : Fin count => AxisPartition 0 1 (cuts edge))
  (cells : (edge : Fin count) → Fin (partitions.get edge).count → Interval)
  (cells_original : ∀ edge cell, cells edge cell =
    (partitions.get edge).intervals[(Fin.cast (partitions.get edge).count_eq cell).val]'(Fin.cast
      (partitions.get edge).count_eq cell).isLt)
  (whole : DependentVector fun edge : Fin count => Prepared (curves edge) 0 1)
  (pieces : DependentVector fun edge : Fin count => DependentVector fun cell : Fin (partitions.get edge).count =>
    Prepared (curves edge) (cells edge cell).lower (cells edge cell).upper)
  (wholePrograms : VectorData RefinementProgram count)
  (programs : DependentVector fun edge : Fin count => VectorData RefinementProgram (partitions.get edge).count)
  (parameter : Rational)
  (wholeAdmitted : ∀ edge, (wholePrograms edge).Admits ((whole.get edge).turningCoefficient parameter))
  (admitted : ∀ edge cell, ((programs.get edge) cell).Admits
    (((pieces.get edge).get cell).turningCoefficient parameter))
  (pieceWords : VectorData (List RefinementProgram) count)
  (pieceWords_original : ∀ edge, pieceWords edge = List.ofFn (fun cell => (programs.get edge) cell))
  (word : List (Fin count))

include cells_original wholeAdmitted admitted pieceWords_original

/-- Genuine retained whole and piece admissions derive the actual ordered word's same-stage geometric discrepancy.

Every original edge occurrence contributes its full original partition.
The supplied whole geometric folds remain unchanged; no program factory,
desired output relation, scanner count or source balance is a premise.
-/
theorem partition_word_samples_le (before after : GeometricApproximation)
    (before_original : before = RefinementProgram.geometricSum (word.map wholePrograms))
    (after_original : after = RefinementProgram.geometricSum (word.flatMap fun edge => pieceWords edge))
    (stage : Nat) : Norm.Basic.normSq (before.sample stage - after.sample stage) ≤
      quarterRadius (partitionWordScale wholePrograms pieceWords word) stage := by
  let first := fun edge => ((wholePrograms edge).model stage).integralSample
  let last := fun edge => (RefinementProgram.geometricSum (pieceWords edge)).sample stage
  have paid (edge : Fin count) : Norm.Basic.normSq (first edge - last edge) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale
        (wholePrograms edge).errorScale (pieceWords edge)) stage := by
    have actual := (whole.get edge).partition_sample_le parameter (partitions.get edge)
      (cells edge) (cells_original edge) (pieces.get edge) (wholePrograms edge) (wholeAdmitted edge)
      (fun cell => (programs.get edge) cell) (admitted edge) stage
    dsimp only [first, last]
    rewrite [pieceWords_original edge]
    exact actual
  exact partition_word_samples_le_ofBounds wholePrograms pieceWords word before after
    before_original after_original stage paid

omit cells_original wholeAdmitted admitted pieceWords_original in
/-- Exact retained row dimensions and program inventories preserve the same flattened piece-program word.

The finite cells remain the original bounded row indices. Exact row
readbacks and the supplied complete occurrence enumeration derive the
flattened table identity, without copying any program bank or deriving
executable occurrence data from a permutation proposition.
-/
theorem partition_word_inventory (sizes : Fin count → Nat)
    (savedPrograms : DependentVector fun edge : Fin count => VectorData RefinementProgram (sizes edge))
    (savedRows : VectorData (List RefinementProgram) count)
    (rowsOriginal : ∀ edge, savedRows edge = List.ofFn (fun cell => (savedPrograms.get edge) cell))
    (ordered : List (Fin count))
    (occurrences : List ((edge : Fin count) × Fin (sizes edge)))
    (inventory : occurrences = ordered.flatMap fun edge =>
      List.ofFn fun cell : Fin (sizes edge) => (⟨edge, cell⟩ : (edge : Fin count) × Fin (sizes edge))) :
    occurrences.map (fun occurrence => (savedPrograms.get occurrence.1) occurrence.2) =
      ordered.flatMap (fun edge => savedRows edge) := by
  rewrite [inventory, Flatten.flatMap_eq, Flatten.map_flatten, Map.map_map, Flatten.flatMap_eq]
  apply congrArg List.flatten
  apply Map.map_congr_left
  intro edge _
  change (List.ofFn (fun cell : Fin (sizes edge) =>
    (⟨edge, cell⟩ : (edge : Fin count) × Fin (sizes edge)))).map
      (fun occurrence => (savedPrograms.get occurrence.1) occurrence.2) = savedRows edge
  rewrite [map_ofFn]
  exact (rowsOriginal edge).symm

variable
    (occurrences : List ((edge : Fin count) × Fin (partitions.get edge).count))
    (inventory : occurrences = word.flatMap fun edge =>
      List.ofFn fun cell : Fin (partitions.get edge).count => (⟨edge, cell⟩ :
        (edge : Fin count) × Fin (partitions.get edge).count))
    (sourceHeads : VectorData CoherentNamed count)
    (sourceHeads_original : ∀ edge, sourceHeads edge = (wholePrograms edge).output)
    (pieceHeads : DependentVector fun edge : Fin count => VectorData CoherentNamed (partitions.get edge).count)
    (pieceHeads_original : ∀ edge cell, (pieceHeads.get edge) cell = ((programs.get edge) cell).output)
    (sourceOutput pieceOutput : CoherentNamed) (before after : GeometricApproximation)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum (word.map wholePrograms))
    (pieceOutput_original : pieceOutput = RefinementProgram.outputSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
    (before_original : before = RefinementProgram.geometricSum (word.map wholePrograms))
    (after_original : after = RefinementProgram.geometricSum
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))

/-- Reassemble actual supplied whole-word and piece-word observations through genuine original partition admissions.

Both ordered whole output folds, both geometric folds and every original
head observation are supplied actual caches. Finite stage bounds derive
the operational comparison and its request payments. The constructor reads
those same observations and builds no replacement whole fold or program.
-/
def partition_word_compare :
    RefinementProgram.OutputSumComparison (word.map wholePrograms)
      (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)) :=
  partition_word_compare_ofBounds wholePrograms pieceWords word
    (fun occurrence => (programs.get occurrence.1) occurrence.2) occurrences
    (partition_word_inventory (fun edge => (partitions.get edge).count)
      programs pieceWords pieceWords_original word occurrences inventory)
    sourceHeads (fun occurrence => (pieceHeads.get occurrence.1) occurrence.2)
    sourceHeads_original (fun occurrence => pieceHeads_original occurrence.1 occurrence.2)
    sourceOutput pieceOutput before after sourceOutput_original pieceOutput_original before_original after_original
    (fun stage edge => by
      have actual := (whole.get edge).partition_sample_le parameter (partitions.get edge)
        (cells edge) (cells_original edge) (pieces.get edge) (wholePrograms edge) (wholeAdmitted edge)
        (fun cell => (programs.get edge) cell) (admitted edge) stage
      rewrite [pieceWords_original edge]
      exact actual)

/-- The reassembly comparison retains both complete supplied original output observations.

Its source and target fields are the actual input caches, not newly
constructed whole folds with only equal names or readings.
-/
theorem partition_word_compare_original :
    let actual := partition_word_compare curves cuts partitions cells cells_original whole pieces wholePrograms programs
      parameter wholeAdmitted admitted pieceWords pieceWords_original word occurrences inventory sourceHeads
      sourceHeads_original pieceHeads pieceHeads_original sourceOutput pieceOutput before after
      sourceOutput_original pieceOutput_original before_original after_original
    actual.first = sourceOutput ∧ actual.last = pieceOutput := ⟨rfl, rfl⟩

end PartitionWords

/-- Compare actual prepared source occurrences through a retained geometric occurrence bijection.

Each source preparation has the same original curve and endpoints as its
mapped target preparation. Their genuine supplied program admissions
therefore identify coefficients through the original derivative readbacks.
The duplicate-free occurrence lists and actual inverse maps derive the
ordered target reassembly. All prepared and program banks remain supplied
original materialized caches; no output or turn equality is a premise.
-/
def reindex_compare {sourceCount targetCount : Nat}
    (sourceCurves : VectorData RationalCurve sourceCount) (targetCurves : VectorData RationalCurve targetCount)
    (sourceFirst sourceLast : VectorData Rational sourceCount)
    (targetFirst targetLast : VectorData Rational targetCount)
    (sources : DependentVector (fun index : Fin sourceCount =>
      Prepared (sourceCurves index) (sourceFirst index) (sourceLast index)))
    (targets : DependentVector (fun index : Fin targetCount =>
      Prepared (targetCurves index) (targetFirst index) (targetLast index)))
    (sourcePrograms : VectorData RefinementProgram sourceCount)
    (targetPrograms : VectorData RefinementProgram targetCount)
    (parameter : Rational)
    (sourceAdmitted : ∀ index, (sourcePrograms index).Admits ((sources.get index).turningCoefficient parameter))
    (targetAdmitted : ∀ index, (targetPrograms index).Admits ((targets.get index).turningCoefficient parameter))
    (sourceIndices : List (Fin sourceCount)) (targetIndices : List (Fin targetCount))
    (bijection : ListBijection sourceIndices targetIndices)
    (sourceNodup : sourceIndices.Nodup) (targetNodup : targetIndices.Nodup)
    (sameCurve : ∀ index, sourceCurves index = targetCurves (bijection.forward index))
    (sameFirst : ∀ index, sourceFirst index = targetFirst (bijection.forward index))
    (sameLast : ∀ index, sourceLast index = targetLast (bijection.forward index)) :
    RefinementProgram.OutputSumComparison
      (sourceIndices.map (fun index => sourcePrograms index))
      (targetIndices.map (fun index => targetPrograms index)) :=
  let retained := RefinementProgram.outputSum_map_compare
    (fun index => sourcePrograms index) (fun index => targetPrograms (bijection.forward index))
    (fun index first last first_eq last_eq => by
      have firstAdmitted : first.Admits ((sources.get index).turningCoefficient parameter) :=
        first_eq.symm ▸ sourceAdmitted index
      have lastAdmitted : last.Admits ((sources.get index).turningCoefficient parameter) :=
        last_eq.symm ▸ ((targetAdmitted (bijection.forward index)).congr
          (fun time _ _ => ((sources.get index).turningCoefficient_congr
            (targets.get (bijection.forward index)) (sameCurve index) (sameFirst index) (sameLast index)
              parameter time).symm))
      exact firstAdmitted.output_equivalent lastAdmitted) sourceIndices
  let last := RefinementProgram.outputSum (targetIndices.map (fun index => targetPrograms index))
  have order : List.Perm
      (sourceIndices.map (fun index => targetPrograms (bijection.forward index)))
      (targetIndices.map (fun index => targetPrograms index)) := by
    have mapped := Purelib.Data.List.Permutation.map (fun index => targetPrograms index)
      (bijection.map_forward_perm sourceNodup targetNodup)
    rewrite [Purelib.Data.List.Map.map_map] at mapped
    exact mapped
  let reordered : Equivalence.NamedEquivalent retained.last.name last.name := by
    rewrite [retained.target_eq]
    exact RefinementProgram.outputSum_reordering order
  RefinementProgram.OutputSumComparison.ofOutputs retained.first last retained.source_eq rfl
    (retained.equivalent.trans reordered)

section PhysicalIntervals

omit lower upper sourceAdmitted leftAdmitted rightAdmitted

/-- The actual signed physical chain and its normalized closed bounds feed the same original observation adopter.

The original interval, source/preparation/program banks, supplied normalized
endpoints, ordered heads and both whole observations remain unchanged.
Only nonzero span and genuine normalized physical bounds are needed for
this shared finite primitive completion.
-/
private def normalized_interval_chain_output_equivalent_ofObservations
    {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (nonzero : last - first ≠ 0)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items,
      (Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item)).Within 0 1)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs)
    (heads : Item → CoherentNamed) (headsOriginal : ∀ item, heads item = (programs item).output)
    (before after : CoherentNamed) (beforeOriginal : before = source.output)
    (afterOriginal : after = RefinementProgram.outputSum word)
    (beforeGeometric afterGeometric : Geometric.GeometricApproximation)
    (beforeGeometricOriginal : beforeGeometric = source.geometric)
    (afterGeometricOriginal : afterGeometric = RefinementProgram.geometricSum word) :
    Equivalence.NamedEquivalent before.name after.name := by
  have normalizedList : normalized =
      items.map (fun item =>
        Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item)) := by
    have displayed : List.ofFn (fun index : Fin normalized.length =>
        Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index))) =
        (List.ofFn occurrences).map
          (fun item => Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item)) :=
      (OfFn.Basic.map_ofFn (function := occurrences) (transform := fun item =>
        Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item))).symm
    exact (OfFn.Basic.ofFn_getElem normalized).symm.trans
      ((OfFn.Basic.ofFn_congr normalizedOriginal).trans
        (displayed.trans (congrArg (List.map (fun item =>
          Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item))) inventory.symm)))
  have normalizedChain : SourceInterval.Chain 0 1 normalized := by
    have actual := Partition.Affine.normalize_chain ⟨first, last⟩ reciprocal reciprocalOriginal nonzero
      (items.map physical) chain
    have displayed : (items.map physical).map (Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal) =
        normalized := (Map.map_map (Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal)
          physical items).trans normalizedList.symm
    exact Eq.mp (congrArg (SourceInterval.Chain 0 1) displayed) actual
  have bounds : ∀ interval ∈ normalized, interval.Within 0 1 := by
    intro interval member
    have displayed := Eq.mp (congrArg (fun values : List SourceInterval => interval ∈ values) normalizedList) member
    obtain ⟨item, retained, original⟩ := Map.mem_map.mp displayed
    exact Eq.mp (congrArg (fun value : SourceInterval => value.Within 0 1) original)
      (within item retained)
  exact RefinementProgram.Admits.chain_output_equivalent_ofObservations normalizedChain bounds sourceAdmitted
    programs occurrences (fun index => (admitted (occurrences index)).congr (by
      intro time _ _
      exact prepared.turningCoefficient_normalized reciprocal reciprocalOriginal nonzero
        (physical (occurrences index)) (normalized[index.val]'index.isLt) (normalizedOriginal index)
        (pieces (occurrences index)) parameter time))
    items inventory word wordOriginal heads headsOriginal before after beforeOriginal afterOriginal
    beforeGeometric afterGeometric beforeGeometricOriginal afterGeometricOriginal

/-- Genuine actual physical intervals reassemble their same whole source through the retained normalized endpoint bank.

The original occurrence list keeps every physical interval, preparation,
program and output head. Its actual endpoint chain and enclosing bounds
normalize using the single supplied parent reciprocal. The literal cached
normalized endpoints derive all coefficient/Jacobian chains; the existing
finite chain comparison then adopts both supplied whole output/geometric
observations. No source, output, scanner or count equality is a premise.
This branch has strictly ordered physical outer endpoints.
-/
def interval_chain_output_equivalent_ofObservations {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (programs : Item → RefinementProgram)
    (items : List Item) (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (word : List RefinementProgram) (heads : Item → CoherentNamed)
    (before after : CoherentNamed) (beforeGeometric afterGeometric : Geometric.GeometricApproximation) :
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) → first < last →
    source.Admits (prepared.turningCoefficient parameter) →
    (∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter)) →
    SourceInterval.Chain first last (items.map physical) →
    (∀ item ∈ items, (physical item).Within first last) →
    items = List.ofFn occurrences →
    (∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index))) →
    word = items.map programs → (∀ item, heads item = (programs item).output) →
    before = source.output → after = RefinementProgram.outputSum word →
    beforeGeometric = source.geometric → afterGeometric = RefinementProgram.geometricSum word →
    Equivalence.NamedEquivalent before.name after.name :=
  fun reciprocalOriginal proper sourceAdmitted admitted chain within inventory normalizedOriginal
      wordOriginal headsOriginal beforeOriginal afterOriginal beforeGeometricOriginal afterGeometricOriginal =>
    normalized_interval_chain_output_equivalent_ofObservations prepared parameter reciprocal reciprocalOriginal
      (Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_pos_direct proper).ne' physical pieces source sourceAdmitted
      programs admitted items chain (fun item member =>
        Partition.Affine.normalize_within ⟨first, last⟩ reciprocal reciprocalOriginal proper
          (physical item) (within item member))
      normalized occurrences inventory normalizedOriginal word wordOriginal heads headsOriginal
      before after beforeOriginal afterOriginal beforeGeometric afterGeometric
      beforeGeometricOriginal afterGeometricOriginal

/-- Genuine descending physical intervals reassemble their retained original observations.

The original physical occurrence chain keeps its decreasing orientation.
Reversed enclosing endpoint bounds and the signed parent reciprocal derive
closed-unit normalized bounds by the original reflection law. The shared
finite primitive completion consumes the same supplied heads, whole folds
and actual admissions; no source, count or output relation is assumed.
-/
def descending_interval_chain_output_equivalent_ofObservations
    {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (proper : last < first)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items,
      (⟨(physical item).finish, (physical item).start⟩ : SourceInterval).Within last first)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs)
    (heads : Item → CoherentNamed) (headsOriginal : ∀ item, heads item = (programs item).output)
    (before after : CoherentNamed) (beforeOriginal : before = source.output)
    (afterOriginal : after = RefinementProgram.outputSum word)
    (beforeGeometric afterGeometric : Geometric.GeometricApproximation)
    (beforeGeometricOriginal : beforeGeometric = source.geometric)
    (afterGeometricOriginal : afterGeometric = RefinementProgram.geometricSum word) :
    Equivalence.NamedEquivalent before.name after.name := by
  have nonzero : last - first ≠ 0 := by
    have positive := Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_pos_direct proper
    intro zero
    have opposite : first - last = -(last - first) := by ring1
    rewrite [zero] at opposite
    exact positive.ne' (opposite.trans (by decide))
  let forwardReciprocal := -reciprocal
  have forwardOriginal : forwardReciprocal = (first - last)⁻¹ := by
    change -reciprocal = (first - last)⁻¹
    have actual : (first - last)⁻¹ = -(last - first)⁻¹ :=
      (congrArg (fun value : Rational => value⁻¹)
        (show first - last = -(last - first) by ring1)).trans
          (Purelib.Data.Rat.Fraction.Field.inv_neg_direct _)
    exact (congrArg Neg.neg reciprocalOriginal).trans actual.symm
  exact normalized_interval_chain_output_equivalent_ofObservations prepared parameter reciprocal reciprocalOriginal
    nonzero physical pieces source sourceAdmitted programs admitted items chain (fun item member =>
      Partition.Affine.normalize_reverse_within ⟨last, first⟩ forwardReciprocal forwardOriginal
        reciprocal reciprocalOriginal proper ⟨(physical item).finish, (physical item).start⟩ (within item member))
    normalized occurrences inventory normalizedOriginal word wordOriginal heads headsOriginal
    before after beforeOriginal afterOriginal beforeGeometric afterGeometric
    beforeGeometricOriginal afterGeometricOriginal

/-- Opposite physical intervals cancel their supplied original affine-source observations.

Both original preparations, partial tables, raw expressions and retained
source bounds derive the two genuine admissions. The same physical curve
domain reflects through the complementary parameter, and the original
coefficient reversal derives cancellation. Both completed heads and both
geometric streams remain supplied caches; no source factory is replayed.
-/
def reverse_affineSources_output_zero_ofObservations {curve : RationalCurve} {first last : Rational}
    (forward : Prepared curve first last) (backward : Prepared curve last first)
    (forwardPartials backwardPartials : VectorData (DensePolynomial Rational) 2)
    (forwardPartialsOriginal : forwardPartials = forward.edge.derivatives)
    (backwardPartialsOriginal : backwardPartials = backward.edge.derivatives)
    (forwardRaw backwardRaw : RationalPolynomial)
    (forwardRawOriginal : forwardRaw = forward.turningExpression forwardPartials 1)
    (backwardRawOriginal : backwardRaw = backward.turningExpression backwardPartials 1)
    (forwardLower forwardUpper forwardNumeratorBound backwardLower backwardUpper backwardNumeratorBound : Rational)
    (forwardSource : RefinementProgram.AffineSource forwardRaw ⟨first, last⟩
      forwardLower forwardUpper forwardNumeratorBound)
    (backwardSource : RefinementProgram.AffineSource backwardRaw ⟨last, first⟩
      backwardLower backwardUpper backwardNumeratorBound)
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      curve.denominatorAt (first + (last - first) * time) ≠ 0)
    (forwardOutput backwardOutput : CoherentNamed)
    (forwardGeometric backwardGeometric : Geometric.GeometricApproximation)
    (forwardOutputOriginal : forwardOutput = forwardSource.program.output)
    (backwardOutputOriginal : backwardOutput = backwardSource.program.output)
    (forwardGeometricOriginal : forwardGeometric = forwardSource.program.geometric)
    (backwardGeometricOriginal : backwardGeometric = backwardSource.program.geometric) :
    Equivalence.NamedEquivalent (CoherentNamed.add forwardOutput backwardOutput).name
      (CoherentNamed.Coherence.exact 0).name := by
  have forwardAdmitted := forward.turningExpression_affineSource_admitted_of_domain
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    forwardPartials forwardPartialsOriginal forwardRaw forwardRawOriginal
    forwardLower forwardUpper forwardNumeratorBound forwardSource defined
  have backwardDefined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      curve.denominatorAt (last + (first - last) * time) ≠ 0 := by
    have complementLower := Arithmetic.sub_nonneg_direct upper
    have complementUpper : 1 - time ≤ 1 :=
      (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq
        (show (1 : Rational) - 0 = 1 by ring1)
    have actual := defined (1 - time) complementLower complementUpper
    rewrite [show first + (last - first) * (1 - time) = last + (first - last) * time by ring1] at actual
    exact actual
  have backwardAdmitted := backward.turningExpression_affineSource_admitted_of_domain
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    backwardPartials backwardPartialsOriginal backwardRaw backwardRawOriginal
    backwardLower backwardUpper backwardNumeratorBound backwardSource backwardDefined
  exact forwardAdmitted.reverse_output_zero_ofObservations backwardAdmitted
    (fun time _ _ => forward.turningCoefficient_reverse backward 1 time)
    forwardOutput backwardOutput forwardGeometric backwardGeometric
    forwardOutputOriginal backwardOutputOriginal forwardGeometricOriginal backwardGeometricOriginal

end PhysicalIntervals

section ParameterizedSources

omit lower upper sourceAdmitted leftAdmitted rightAdmitted

open Purelib.Algebra.Quadratic (Pair)

/-- Actual normalized first jets transport the same original programme admission to the target turning coefficient.

The retained coefficient already includes the actual signed parameter
speed. A constant nonzero frame multiplier and the full varying radial
clearing jet derive the target meaning. The programme, models, error scales,
heads and observations remain unchanged, and no source comparison or scan
is constructed. Reparameterized output comparison needs its separate paid
parameter bounds and original observation controllers.
-/
theorem admitted_of_scaled_tangent_pullback
    {sourceCurve targetCurve : RationalCurve} {sourceFirst sourceLast targetFirst targetLast : Rational}
    (source : Prepared sourceCurve sourceFirst sourceLast) (target : Prepared targetCurve targetFirst targetLast)
    (parameter : Rational) (positive : 0 < parameter)
    (factor : Pair Rational parameter) (factorNonzero : factor ≠ 0)
    (mapped speed clearing clearingRate : Rational → Rational)
    (clearingNonzero : ∀ time, 0 ≤ time → time ≤ 1 → clearing time ≠ 0)
    (sourceNonzero : ∀ time, 0 ≤ time → time ≤ 1 →
      source.position parameter (sourceFirst + (sourceLast - sourceFirst) * mapped time) ≠ 0)
    (positionOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      target.position parameter (targetFirst + (targetLast - targetFirst) * time) =
        Pair.scale (clearing time)
          (factor * source.position parameter (sourceFirst + (sourceLast - sourceFirst) * mapped time)))
    (tangentOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (targetLast - targetFirst)
        (target.tangent parameter (targetFirst + (targetLast - targetFirst) * time)) =
          Pair.scale (clearing time)
            (factor * Pair.scale ((sourceLast - sourceFirst) * speed time)
              (source.tangent parameter (sourceFirst + (sourceLast - sourceFirst) * mapped time))) +
          Pair.scale (clearingRate time)
            (factor * source.position parameter (sourceFirst + (sourceLast - sourceFirst) * mapped time)))
    (program : RefinementProgram)
    (admitted : program.Admits (fun time =>
      source.turningCoefficient parameter (mapped time) * (⟨speed time, 0⟩ : Canonical))) :
    program.Admits (target.turningCoefficient parameter) :=
  admitted.congr (fun time lower upper =>
    (source.turningCoefficient_pullback_of_scaled_tangent target positive factor factorNonzero time
      (mapped time) (speed time) (clearing time) (clearingRate time) (clearingNonzero time lower upper)
      (sourceNonzero time lower upper) (positionOriginal time lower upper) (tangentOriginal time lower upper)).symm)

end ParameterizedSources

section PhysicalChainSamples

omit lower upper sourceAdmitted leftAdmitted rightAdmitted

open Purelib.Data.Gaussian

/-- A retained physical interval chain pays the whole programme sample against its same ordered leaf programmes.

The original signed parent span is nonzero. Genuine normalized interval
bounds and the retained occurrence inventory transport the actual turning
coefficients through the original affine jets. The same finite polynomial
primitive telescopes with the original restriction allowance; no output,
period or desired integral equation is supplied.
-/
theorem interval_chain_sample_le {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (nonzero : last - first ≠ 0)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items,
      (Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item)).Within 0 1)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - (RefinementProgram.geometricSum word).sample stage) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale source.errorScale word) stage := by
  have normalizedList : normalized =
      items.map (fun item =>
        Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item)) := by
    have displayed := (OfFn.Basic.map_ofFn (function := occurrences) (transform := fun item =>
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item))).symm
    exact (OfFn.Basic.ofFn_getElem normalized).symm.trans
      ((OfFn.Basic.ofFn_congr normalizedOriginal).trans
        (displayed.trans (congrArg (List.map (fun item =>
          Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item))) inventory.symm)))
  have normalizedChain : SourceInterval.Chain 0 1 normalized := by
    have actual := Partition.Affine.normalize_chain ⟨first, last⟩ reciprocal reciprocalOriginal nonzero
      (items.map physical) chain
    have displayed := (Map.map_map
      (Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal) physical items).trans normalizedList.symm
    exact Eq.mp (congrArg (SourceInterval.Chain 0 1) displayed) actual
  have bounds : ∀ span ∈ normalized, span.Within 0 1 := by
    intro span member
    have displayed := Eq.mp (congrArg (fun values : List SourceInterval => span ∈ values) normalizedList) member
    obtain ⟨item, retained, original⟩ := Map.mem_map.mp displayed
    exact Eq.mp (congrArg (fun value : SourceInterval => value.Within 0 1) original) (within item retained)
  have actual := RefinementProgram.Admits.chain_sample_le normalizedChain bounds sourceAdmitted
    (fun index => programs (occurrences index)) (fun index => (admitted (occurrences index)).congr (by
      intro time _ _
      exact prepared.turningCoefficient_normalized reciprocal reciprocalOriginal nonzero
        (physical (occurrences index)) (normalized[index.val]'index.isLt) (normalizedOriginal index)
        (pieces (occurrences index)) parameter time)) stage
  have actualWord : word = List.ofFn (fun index => programs (occurrences index)) :=
    wordOriginal.trans ((congrArg (List.map programs) inventory).trans OfFn.Basic.map_ofFn)
  rewrite [← actualWord] at actual
  exact actual

end PhysicalChainSamples

section ObservedPartitions

omit lower upper sourceAdmitted leftAdmitted rightAdmitted

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

variable {curve : RationalCurve} (prepared : Prepared curve 0 1)
variable (parameter : Rational) {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
variable (cells : Fin partition.count → Interval)
variable (original : ∀ index, cells index =
  partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
variable (pieces : DependentVector fun index : Fin partition.count =>
  Prepared curve (cells index).lower (cells index).upper)
variable (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
variable (programs : Fin partition.count → RefinementProgram)
variable (admitted : ∀ index, (programs index).Admits ((pieces.get index).turningCoefficient parameter))
variable (positions : List (Fin partition.count)) (word : List RefinementProgram)
variable (wordOriginal : positions.map programs = word) (exhaustive : word = List.ofFn programs)
variable (whole : source.Observation) (observations : ∀ index, (programs index).Observation)
variable (fold : Sum.ObservedFold (fun index => (observations index).output)
  (fun index => (observations index).geometric) positions)

/-- Original partition admissions pay the missing whole-to-word comparison through the same complete saved observations.

The exhaustive finite cell word and both original derivative banks derive
the actual model-sample discrepancy. Only its middle geometric comparison
is constructed; the whole Observation controller and supplied fold relation
remain the exact retained factors in their original order.
-/
def partition_output_equivalent_ofObservedFold : NamedEquivalent whole.output.name fold.value.name :=
  RefinementProgram.whole_word_output_equivalent_ofObservedFold source programs positions word wordOriginal
    whole observations fold (RefinementProgram.Admits.restrictionScale source.errorScale word)
    (RefinementProgram.Admits.restrictionScale_nonneg _ source.errorScale_nonneg _) (by
      intro stage
      have paid := prepared.partition_sample_le parameter partition cells original pieces source sourceAdmitted
        programs admitted stage
      rewrite [← exhaustive, RefinementProgram.geometricSum_sample_eq_gaussianSum] at paid
      exact paid)

/-- The complete partition factory preserves the original whole and folded controllers and derived sample payment. -/
theorem partition_output_equivalent_ofObservedFold_original
    (samples : ∀ stage, normSq ((source.model stage).integralSample -
      gaussianSum (word.map fun actual => (actual.model stage).integralSample)) ≤
        quarterRadius (RefinementProgram.Admits.restrictionScale source.errorScale word) stage) :
    partition_output_equivalent_ofObservedFold prepared parameter partition cells original pieces source sourceAdmitted
      programs admitted positions word wordOriginal exhaustive whole observations fold =
    RefinementProgram.whole_word_output_equivalent_ofObservedFold source programs positions word wordOriginal
      whole observations fold (RefinementProgram.Admits.restrictionScale source.errorScale word)
      (RefinementProgram.Admits.restrictionScale_nonneg _ source.errorScale_nonneg _) samples := by rfl

end ObservedPartitions

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

section ObservedChains

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration
open Purelib.Integration.Partition renaming Interval → SourceInterval
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

/-- Genuine signed interval jets pay a whole source against its same retained observation fold.

The actual normalized interval chain and original programme admissions
derive the model-sample bound. Only the missing geometric factor is
constructed; both supplied observation controllers and the exact ordered
fold relation remain the original outer factors.
-/
private def normalized_interval_chain_output_equivalent_ofObservedFold
    {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (nonzero : last - first ≠ 0)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items,
      (Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical item)).Within 0 1)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items) : NamedEquivalent whole.output.name fold.value.name :=
  RefinementProgram.whole_word_output_equivalent_ofObservedFold source programs items word wordOriginal.symm
    whole observations fold (RefinementProgram.Admits.restrictionScale source.errorScale word)
    (RefinementProgram.Admits.restrictionScale_nonneg _ source.errorScale_nonneg _) (by
      intro stage
      have paid := prepared.interval_chain_sample_le parameter reciprocal reciprocalOriginal nonzero
        physical pieces source sourceAdmitted programs admitted items chain within normalized occurrences inventory
        normalizedOriginal word wordOriginal stage
      rewrite [RefinementProgram.geometricSum_sample_eq_gaussianSum] at paid
      exact paid)

/-- A proper physical interval chain adopts its original whole observation and exact ordered piece fold.

Every physical occurrence retains its interval, programme, preparation and
complete observation. The original reciprocal and normalized endpoint
readbacks derive the signed coefficient chain and finite sample payment;
no programme, output, observation or fold factor is prepared again.
-/
def interval_chain_output_equivalent_ofObservedFold
    {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (proper : first < last)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items, (physical item).Within first last)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items) : NamedEquivalent whole.output.name fold.value.name :=
  normalized_interval_chain_output_equivalent_ofObservedFold prepared parameter reciprocal reciprocalOriginal
    (Arithmetic.sub_pos_direct proper).ne' physical pieces source sourceAdmitted programs admitted items chain
    (fun item member => Partition.Affine.normalize_within ⟨first, last⟩ reciprocal reciprocalOriginal proper
      (physical item) (within item member))
    normalized occurrences inventory normalizedOriginal word wordOriginal whole observations fold

/-- A descending physical chain preserves its negative widths and both original saved comparison factors.

The genuine reversed enclosing bounds and the same signed reciprocal
derive closed-unit normalization. The original programmes, first jets,
ordered occurrences, observations and saved fold are then adopted by the
same finite primitive completion as in the proper branch.
-/
def descending_interval_chain_output_equivalent_ofObservedFold
    {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (proper : last < first)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items,
      (⟨(physical item).finish, (physical item).start⟩ : SourceInterval).Within last first)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items) : NamedEquivalent whole.output.name fold.value.name := by
  have nonzero : last - first ≠ 0 := by
    have positive := Arithmetic.sub_pos_direct proper
    intro zero
    have opposite : first - last = -(last - first) := by ring1
    rewrite [zero] at opposite
    exact positive.ne' (opposite.trans (by decide))
  let forwardReciprocal := -reciprocal
  have forwardOriginal : forwardReciprocal = (first - last)⁻¹ := by
    have actual : (first - last)⁻¹ = -(last - first)⁻¹ :=
      (congrArg (fun value : Rational => value⁻¹)
        (show first - last = -(last - first) by ring1)).trans (Fraction.Field.inv_neg_direct _)
    exact (congrArg Neg.neg reciprocalOriginal).trans actual.symm
  exact normalized_interval_chain_output_equivalent_ofObservedFold prepared parameter reciprocal reciprocalOriginal
    nonzero physical pieces source sourceAdmitted programs admitted items chain (fun item member =>
      Partition.Affine.normalize_reverse_within ⟨last, first⟩ forwardReciprocal forwardOriginal
        reciprocal reciprocalOriginal proper ⟨(physical item).finish, (physical item).start⟩ (within item member))
    normalized occurrences inventory normalizedOriginal word wordOriginal whole observations fold

/-- The complete signed-chain controller retains the same supplied observation and fold factors. -/
theorem interval_chain_output_equivalent_ofObservedFold_original
    {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (proper : first < last)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items, (physical item).Within first last)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (samples : ∀ stage, normSq ((source.model stage).integralSample -
      gaussianSum (word.map fun actual => (actual.model stage).integralSample)) ≤
        quarterRadius (RefinementProgram.Admits.restrictionScale source.errorScale word) stage) :
    interval_chain_output_equivalent_ofObservedFold prepared parameter reciprocal reciprocalOriginal proper
      physical pieces source sourceAdmitted
      programs admitted items chain within normalized occurrences inventory normalizedOriginal word wordOriginal
      whole observations fold =
        RefinementProgram.whole_word_output_equivalent_ofObservedFold source programs items word wordOriginal.symm
          whole observations fold (RefinementProgram.Admits.restrictionScale source.errorScale word)
          (RefinementProgram.Admits.restrictionScale_nonneg _ source.errorScale_nonneg _) samples := by rfl

/-- The complete signed-chain controller retains the same supplied observation and fold factors. -/
theorem descending_interval_chain_output_equivalent_ofObservedFold_original
    {Item : Type} {curve : RationalCurve} {first last : Rational}
    (prepared : Prepared curve first last) (parameter reciprocal : Rational)
    (reciprocalOriginal : reciprocal = (last - first)⁻¹) (proper : last < first)
    (physical : Item → SourceInterval)
    (pieces : (item : Item) → Prepared curve (physical item).start (physical item).finish)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (prepared.turningCoefficient parameter))
    (programs : Item → RefinementProgram)
    (admitted : ∀ item, (programs item).Admits ((pieces item).turningCoefficient parameter))
    (items : List Item) (chain : SourceInterval.Chain first last (items.map physical))
    (within : ∀ item ∈ items,
      (⟨(physical item).finish, (physical item).start⟩ : SourceInterval).Within last first)
    (normalized : List SourceInterval) (occurrences : Fin normalized.length → Item)
    (inventory : items = List.ofFn occurrences)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨first, last⟩ reciprocal reciprocalOriginal (physical (occurrences index)))
    (word : List RefinementProgram) (wordOriginal : word = items.map programs)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (samples : ∀ stage, normSq ((source.model stage).integralSample -
      gaussianSum (word.map fun actual => (actual.model stage).integralSample)) ≤
        quarterRadius (RefinementProgram.Admits.restrictionScale source.errorScale word) stage) :
    descending_interval_chain_output_equivalent_ofObservedFold prepared parameter reciprocal reciprocalOriginal proper
      physical pieces source sourceAdmitted
      programs admitted items chain within normalized occurrences inventory normalizedOriginal word wordOriginal
      whole observations fold =
        RefinementProgram.whole_word_output_equivalent_ofObservedFold source programs items word wordOriginal.symm
          whole observations fold (RefinementProgram.Admits.restrictionScale source.errorScale word)
          (RefinementProgram.Admits.restrictionScale_nonneg _ source.errorScale_nonneg _) samples := by rfl

end ObservedChains

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
