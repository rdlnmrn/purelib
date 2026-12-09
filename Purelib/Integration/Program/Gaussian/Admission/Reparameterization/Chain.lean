module
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation

public import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Rat.Interval.Partition
import Purelib.Data.List.Map
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Norm.Sum.Bounds

/-!
# Nonlinear source reparameterizations along an original finite chain

The same whole-source polynomial primitive is read at the actual endpoints
of each retained parameter map. Its finite increments telescope through the
original chain. Genuine cell admissions and secant/remainder bounds pay
the difference from the original ordered source word.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration
open Purelib.Integration.Program
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

/-- Compute the paid finite error scale of the actual ordered nonlinear source occurrences. -/
@[expose] def reparameterizationScale {Item : Type} (sourceScale : Rational)
    (programs : Item → RefinementProgram) (tangentBound : Item → Rational) : List Item → Rational
  | [] => 0
  | head :: tail => 2 * (4 * (tangentBound head * sourceScale + (programs head).errorScale) +
      reparameterizationScale sourceScale programs tangentBound tail)

/-- Genuine nonnegative source and tangent bounds make the actual finite nonlinear scale nonnegative. -/
theorem reparameterizationScale_nonneg {Item : Type} (sourceScale : Rational) (sourceNonnegative : 0 ≤ sourceScale)
    (programs : Item → RefinementProgram) (tangentBound : Item → Rational)
    (bounds : ∀ item, 0 ≤ tangentBound item) :
    ∀ items, 0 ≤ reparameterizationScale sourceScale programs tangentBound items
  | [] => Basic.le_refl _
  | head :: tail => Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (by decide)
          (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct (bounds head) sourceNonnegative)
            (programs head).errorScale_nonneg))
        (reparameterizationScale_nonneg sourceScale sourceNonnegative programs tangentBound bounds tail))

/-- The same original source-cell primitive telescopes through every actual nonlinear occurrence endpoint. -/
private theorem chain_cell_sample_le {Item : Type} {source : RefinementProgram}
    {coefficient : Rational → Canonical} (programs : Item → RefinementProgram)
    (map tangent : Item → Rational → Rational) (tangentBound displacementBound remainderBound : Item → Rational)
    (admitted : ∀ item, (programs item).Admits (fun time => coefficient (map item time) *
      (⟨tangent item time, 0⟩ : Canonical)))
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (stage : Nat) (sourceCell : CellModel) (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval
        sourceCell.polynomial ⟨time, 0⟩ - coefficient time) ≤ sourceCell.weightedAllowance) :
    ∀ items {start finish : Rational},
      Partition.Interval.Chain start finish (items.map (fun item => ⟨map item 0, map item 1⟩)) →
      let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
      Norm.Basic.normSq (primitive.value.eval (⟨finish, 0⟩ : Canonical) -
        primitive.value.eval (⟨start, 0⟩ : Canonical) - (geometricSum (items.map programs)).sample stage) ≤
          quarterRadius (reparameterizationScale source.errorScale programs tangentBound items) stage := by
  intro items
  induction items with
  | nil =>
    intro start finish chain
    cases chain
    dsimp only [List.map_nil, geometricSum]
    change Norm.Basic.normSq (_ - _ - (0 : Canonical)) ≤ _
    rewrite [Gaussian.Basic.sub_self, Gaussian.Basic.sub_zero, Norm.Basic.normSq_zero]
    exact quarterRadius_nonneg (Basic.le_refl _) stage
  | cons item items induction =>
    intro start finish chain
    cases chain with
    | cons rest =>
      have first := reparameterization_cell_sample_le (admitted item) (map item) (tangent item) (inside item)
        (tangentBound item) (displacementBound item) (remainderBound item)
        (tangentNonnegative item) (remainderNonnegative item) (tangent_le item) (displacement item)
        (remainder item) (fun _ _ _ => rfl) stage sourceCell sourceOriginal sourcePaid
      have later := induction rest
      dsimp only at first later ⊢
      change Norm.Basic.normSq (_ - _ - (((programs item).model stage).integralSample +
        (geometricSum (items.map programs)).sample stage)) ≤
          quarterRadius (2 * (4 * (tangentBound item * source.errorScale + (programs item).errorScale) +
            reparameterizationScale source.errorScale programs tangentBound items)) stage
      have identity (a b c d e : Canonical) : a - b - (d + e) = (c - b - d) + (a - c - e) := by ring1
      rewrite [identity _ _ ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
        Primitive.unitBox).value.eval (⟨map item 1, 0⟩ : Canonical))]
      exact ((Norm.Bounds.normSq_add_le_two _ _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first later)
          (by decide : (0 : Rational) ≤ 2))).trans_eq (by
            rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
            ring1)

/-- Actual whole-cell nonlinear admissions derive the original ordered word's finite sample comparison.

Each original source map retains its true whole-unit image, tangent and
quadratic coordinate remainder. The exact endpoint chain telescopes one
primitive of the same original whole-source cell, without assigning an
integral or assuming any output equality.
-/
theorem chain_reparameterization_sample_le {Item : Type} {source : RefinementProgram}
    {coefficient : Rational → Canonical} (sourceAdmitted : source.Admits coefficient)
    (programs : Item → RefinementProgram) (items : List Item)
    (map tangent : Item → Rational → Rational)
    (chain : Partition.Interval.Chain 0 1 (items.map (fun item => ⟨map item 0, map item 1⟩)))
    (tangentBound displacementBound remainderBound : Item → Rational)
    (admitted : ∀ item, (programs item).Admits (fun time => coefficient (map item time) *
      (⟨tangent item time, 0⟩ : Canonical)))
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - (geometricSum (items.map programs)).sample stage) ≤
      quarterRadius (reparameterizationScale source.errorScale programs tangentBound items) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have actual := chain_cell_sample_le programs map tangent tangentBound displacementBound remainderBound admitted
    inside tangentNonnegative remainderNonnegative tangent_le displacement remainder stage sourceCell sourceOriginal
    sourcePaid items chain
  dsimp only at actual
  change Norm.Basic.normSq ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
    Primitive.unitBox).value.eval 1 - (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
      Primitive.unitBox).value.eval 0 - (geometricSum (items.map programs)).sample stage) ≤ _ at actual
  rewrite [Primitive.displacedPrimitive_increment] at actual
  have same : (source.model stage).integralSample = sourceCell.integralSample := by
    change (Purelib.Integration.Polynomial.Gaussian.Path.Basic.PathModel.mk
      (source.model stage).cells).integralSample = _
    rewrite [sourceOriginal]
    exact Purelib.Integration.Polynomial.Gaussian.Path.Basic.PathModel.singleton_integralSample sourceCell
  rewrite [same]
  exact actual

/-- Adopt the original whole-source and nonlinear-word observations through their actual finite endpoint chain.

Every per-occurrence head and both whole output/geometric folds remain
supplied caches. The source comparison is derived from actual coefficient
admissions, true map bounds and the same original polynomial telescope.
-/
def chain_reparameterization_output_equivalent_ofObservations {Item : Type} {source : RefinementProgram}
    {coefficient : Rational → Canonical} (sourceAdmitted : source.Admits coefficient)
    (programs : Item → RefinementProgram) (items : List Item)
    (map tangent : Item → Rational → Rational)
    (chain : Partition.Interval.Chain 0 1 (items.map (fun item => ⟨map item 0, map item 1⟩)))
    (tangentBound displacementBound remainderBound : Item → Rational)
    (admitted : ∀ item, (programs item).Admits (fun time => coefficient (map item time) *
      (⟨tangent item time, 0⟩ : Canonical)))
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (word : List RefinementProgram) (word_eq : word = items.map programs)
    (heads : Item → CoherentNamed) (heads_eq : ∀ item, heads item = (programs item).output)
    (first last : CoherentNamed) (first_eq : first = source.output) (last_eq : last = outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = source.geometric) :
    (after_eq : after = geometricSum word) → Equivalence.NamedEquivalent first.name last.name :=
  fun after_eq =>
  (Comparison.output_equivalent_geometric_ofObservations source first before first_eq before_eq).trans
    ((Comparison.geometricNamed_equivalent_of_samples_close before after
      (reparameterizationScale source.errorScale programs tangentBound items)
      (reparameterizationScale_nonneg source.errorScale source.errorScale_nonneg programs tangentBound
        tangentNonnegative items) (by
          intro stage
          have actual := chain_reparameterization_sample_le sourceAdmitted programs items map tangent chain
            tangentBound displacementBound remainderBound admitted inside tangentNonnegative remainderNonnegative
            tangent_le displacement remainder stage
          rewrite [before_eq, after_eq, word_eq, RefinementProgram.geometric_sample]
          exact actual)).trans
      (outputSum_equivalent_geometricSum_ofObservations programs heads heads_eq items last after
        (last_eq.trans (congrArg outputSum word_eq))
        (after_eq.trans (congrArg geometricSum word_eq))).symm)

/-- Compose the actual coefficient errors through the original ordered nonlinear endpoint chain. -/
@[expose] def reparameterizationError {Item : Type} (error : Item → Rational) : List Item → Rational
  | [] => 0
  | head :: tail => 2 * (8 * error head + reparameterizationError error tail)

/-- Nonnegative per-occurrence coefficient allowances make their retained chain budget nonnegative. -/
theorem reparameterizationError_nonneg {Item : Type} (error : Item → Rational)
    (nonnegative : ∀ item, 0 ≤ error item) : ∀ items, 0 ≤ reparameterizationError error items
  | [] => Basic.le_refl _
  | head :: tail => Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct (by decide) (nonnegative head))
        (reparameterizationError_nonneg error nonnegative tail))

/-- The same original source-cell primitive retains the finite discrepancy at every nonlinear occurrence. -/
private theorem chain_cell_sample_le_of_error {Item : Type} {source : RefinementProgram}
    {coefficient : Rational → Canonical} (programs : Item → RefinementProgram)
    (map tangent : Item → Rational → Rational) (tangentBound displacementBound remainderBound : Item → Rational)
    (second : Item → Rational → Canonical) (admitted : ∀ item, (programs item).Admits (second item))
    (error : Item → Rational)
    (coefficientError : ∀ item time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (coefficient (map item time) * (⟨tangent item time, 0⟩ : Canonical) - second item time) ≤ error item)
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (stage : Nat) (sourceCell : CellModel) (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval
        sourceCell.polynomial ⟨time, 0⟩ - coefficient time) ≤ sourceCell.weightedAllowance) :
    ∀ items {start finish : Rational},
      Partition.Interval.Chain start finish (items.map (fun item => ⟨map item 0, map item 1⟩)) →
      let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
      Norm.Basic.normSq (primitive.value.eval (⟨finish, 0⟩ : Canonical) -
        primitive.value.eval (⟨start, 0⟩ : Canonical) - (geometricSum (items.map programs)).sample stage) ≤
          quarterRadius (2 * reparameterizationScale source.errorScale programs tangentBound items) stage +
            reparameterizationError error items := by
  intro items
  induction items with
  | nil =>
    intro start finish chain
    cases chain
    dsimp only [List.map_nil, geometricSum]
    change Norm.Basic.normSq (_ - _ - (0 : Canonical)) ≤ _
    rewrite [Gaussian.Basic.sub_self, Gaussian.Basic.sub_zero, Norm.Basic.normSq_zero]
    change 0 ≤ quarterRadius (2 * 0) stage + 0
    exact (quarterRadius_nonneg (by decide : (0 : Rational) ≤ 2 * 0) stage).trans_eq (by ring1)
  | cons item items induction =>
    intro start finish chain
    cases chain with
    | cons rest =>
      have first := reparameterization_cell_sample_le_of_error (admitted item) (map item) (tangent item) (inside item)
        (tangentBound item) (displacementBound item) (remainderBound item)
        (tangentNonnegative item) (remainderNonnegative item) (tangent_le item) (displacement item)
        (remainder item) (error item) (coefficientError item) stage sourceCell sourceOriginal sourcePaid
      have later := induction rest
      dsimp only at first later ⊢
      change Norm.Basic.normSq (_ - _ - (((programs item).model stage).integralSample +
        (geometricSum (items.map programs)).sample stage)) ≤
          quarterRadius (2 * (2 * (4 * (tangentBound item * source.errorScale + (programs item).errorScale) +
            reparameterizationScale source.errorScale programs tangentBound items))) stage +
              2 * (8 * error item + reparameterizationError error items)
      have identity (a b c d e : Canonical) : a - b - (d + e) = (c - b - d) + (a - c - e) := by ring1
      rewrite [identity _ _ ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
        Primitive.unitBox).value.eval (⟨map item 1, 0⟩ : Canonical))]
      exact ((Norm.Bounds.normSq_add_le_two _ _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first later)
          (by decide : (0 : Rational) ≤ 2))).trans_eq (by
            rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
            ring1)

/-- Actual nonlinear chain admissions retain shrinking model errors and the physical coefficient discrepancy.

One primitive of the same original whole-source cell telescopes through
the retained endpoint chain. Each target programme admits its actual
coefficient, whose discrepancy from the source pullback remains explicitly
paid; no source-output or integral equality is an input or conclusion.
-/
theorem chain_reparameterization_sample_le_of_error {Item : Type} {source : RefinementProgram}
    {coefficient : Rational → Canonical} (sourceAdmitted : source.Admits coefficient)
    (programs : Item → RefinementProgram) (items : List Item)
    (map tangent : Item → Rational → Rational)
    (chain : Partition.Interval.Chain 0 1 (items.map (fun item => ⟨map item 0, map item 1⟩)))
    (tangentBound displacementBound remainderBound : Item → Rational)
    (second : Item → Rational → Canonical) (admitted : ∀ item, (programs item).Admits (second item))
    (error : Item → Rational)
    (coefficientError : ∀ item time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (coefficient (map item time) * (⟨tangent item time, 0⟩ : Canonical) - second item time) ≤ error item)
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample -
      (geometricSum (items.map programs)).sample stage) ≤
      quarterRadius (2 * reparameterizationScale source.errorScale programs tangentBound items) stage +
        reparameterizationError error items := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have actual := chain_cell_sample_le_of_error programs map tangent tangentBound displacementBound remainderBound
    second admitted error coefficientError inside tangentNonnegative remainderNonnegative
    tangent_le displacement remainder
    stage sourceCell sourceOriginal
    sourcePaid items chain
  dsimp only at actual
  change Norm.Basic.normSq ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
    Primitive.unitBox).value.eval 1 - (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
      Primitive.unitBox).value.eval 0 - (geometricSum (items.map programs)).sample stage) ≤ _ at actual
  rewrite [Primitive.displacedPrimitive_increment] at actual
  have same : (source.model stage).integralSample = sourceCell.integralSample := by
    change (Purelib.Integration.Polynomial.Gaussian.Path.Basic.PathModel.mk
      (source.model stage).cells).integralSample = _
    rewrite [sourceOriginal]
    exact Purelib.Integration.Polynomial.Gaussian.Path.Basic.PathModel.singleton_integralSample sourceCell
  rewrite [same]
  exact actual

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

/-- The same ordered endpoint chain telescopes the supplied original primitive increments. -/
private theorem chain_increment_sum {Item : Type} (value : Rational → Canonical)
    (map : Item → Rational → Rational) (items : List Item) :
    ∀ {start finish : Rational},
    Partition.Interval.Chain start finish (items.map (fun item => ⟨map item 0, map item 1⟩)) →
    Norm.Sum.Basic.gaussianSum (items.map (fun item => value (map item 1) - value (map item 0))) =
      value finish - value start := by
  induction items with
  | nil =>
      intro start finish chain
      cases chain
      exact (Basic.sub_self _).symm
  | cons item items retained =>
      intro start finish chain
      cases chain with
      | cons rest =>
          change value (map item 1) - value (map item 0) +
            Norm.Sum.Basic.gaussianSum (items.map (fun entry => value (map entry 1) - value (map entry 0))) = _
          rewrite [retained rest]
          ring1

/-- The same finite heterogeneous budgets separate their common-stage sampling and physical errors. -/
private theorem count_quarter_errors {Item : Type} (items : List Item)
    (scale error : Item → Rational) (stage : Nat) :
    (items.length : Rational) *
      Squares.coordinateSum (items.map (fun item => quarterRadius (scale item) stage + 8 * error item)) =
      quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map scale)) stage +
        8 * (items.length : Rational) * Squares.coordinateSum (items.map error) := by
  have sum : Squares.coordinateSum
      (items.map (fun item => quarterRadius (scale item) stage + 8 * error item)) =
      Squares.coordinateSum (items.map scale) * (1 / 4 : Rational) ^ stage +
        8 * Squares.coordinateSum (items.map error) := by
    induction items with
    | nil =>
        change 0 = 0 * _ + 8 * 0
        ring1
    | cons item tail retained =>
        change quarterRadius (scale item) stage + 8 * error item +
          Squares.coordinateSum (tail.map (fun entry => quarterRadius (scale entry) stage + 8 * error entry)) =
            (scale item + Squares.coordinateSum (tail.map scale)) * _ +
              8 * (error item + Squares.coordinateSum (tail.map error))
        rewrite [retained, quarterRadius_eq_mul_pow]
        generalize (1 / 4 : Rational) ^ stage = decay
        ring1
  rewrite [sum, quarterRadius_eq_mul_pow]
  generalize (1 / 4 : Rational) ^ stage = decay
  ring1

/-- Actual nonlinear source occurrences pay their ordered sum by the genuine occurrence count.

The original source-cell primitive telescopes through the same endpoint
chain. A single finite Cauchy estimate combines the original per-entry
sample bounds, retaining repeated and signed occurrences. The result
separates the shrinking sampling scale from the fixed coefficient errors;
no source-output equality, endpoint closure or refinement is assumed.
-/
theorem chain_reparameterization_sample_le_sum_of_error {Item : Type} {source : RefinementProgram}
    {coefficient : Rational → Canonical} (sourceAdmitted : source.Admits coefficient)
    (programs : Item → RefinementProgram) (items : List Item)
    (map tangent : Item → Rational → Rational)
    (chain : Partition.Interval.Chain 0 1 (items.map (fun item => ⟨map item 0, map item 1⟩)))
    (tangentBound displacementBound remainderBound : Item → Rational)
    (second : Item → Rational → Canonical) (admitted : ∀ item, (programs item).Admits (second item))
    (error : Item → Rational)
    (coefficientError : ∀ item time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (coefficient (map item time) * (⟨tangent item time, 0⟩ : Canonical) - second item time) ≤ error item)
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample -
      (geometricSum (items.map programs)).sample stage) ≤
      quarterRadius ((items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
        8 * (tangentBound item * source.errorScale + (programs item).errorScale)))) stage +
      8 * (items.length : Rational) * Squares.coordinateSum (items.map error) := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
  let value (time : Rational) := primitive.value.eval (⟨time, 0⟩ : Canonical)
  have each (item : Item) :
      Norm.Basic.normSq (value (map item 1) - value (map item 0) - ((programs item).model stage).integralSample) ≤
        quarterRadius (8 * (tangentBound item * source.errorScale + (programs item).errorScale)) stage +
          8 * error item :=
    reparameterization_cell_sample_le_of_error (admitted item) (map item) (tangent item) (inside item)
      (tangentBound item) (displacementBound item) (remainderBound item)
      (tangentNonnegative item) (remainderNonnegative item) (tangent_le item) (displacement item)
      (remainder item) (error item) (coefficientError item) stage sourceCell sourceOriginal sourcePaid
  have paid := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum items
    (fun item => value (map item 1) - value (map item 0))
    (fun item => ((programs item).model stage).integralSample)
    (fun item => quarterRadius (8 * (tangentBound item * source.errorScale + (programs item).errorScale)) stage +
      8 * error item) (fun item _ => each item)
  have terminal := chain_increment_sum value map items chain
  have samples := geometricSum_sample_eq_gaussianSum (items.map programs) stage
  rewrite [Map.map_map] at samples
  change (geometricSum (items.map programs)).sample stage = Norm.Sum.Basic.gaussianSum
    (items.map (fun item => ((programs item).model stage).integralSample)) at samples
  rewrite [terminal, ← samples, count_quarter_errors] at paid
  have same : (source.model stage).integralSample = sourceCell.integralSample := by
    change (PathModel.mk
      (source.model stage).cells).integralSample = _
    rewrite [sourceOriginal]
    exact PathModel.singleton_integralSample sourceCell
  change Norm.Basic.normSq ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
    Primitive.unitBox).value.eval 1 - (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell)
      Primitive.unitBox).value.eval 0 - (geometricSum (items.map programs)).sample stage) ≤ _ at paid
  rewrite [Primitive.displacedPrimitive_increment] at paid
  rewrite [same]
  exact paid

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

end

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Integration

/-- Genuine finite chain bounds pay the same supplied whole observation and original observed word.

The original programme primitive and endpoint chain derive the model-sample
bound. Exact observation readbacks adopt the saved geometric streams and
fold without preparing a head, controller or proper tail. The coefficient
error and shrinking source-stage payment remain separate quantities.
-/
theorem chain_reparameterization_observed_sample_le_of_error
    {Item : Type} {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Item → RefinementProgram) (items : List Item)
    (map tangent : Item → Rational → Rational)
    (chain : Partition.Interval.Chain 0 1 (items.map (fun item => ⟨map item 0, map item 1⟩)))
    (tangentBound displacementBound remainderBound : Item → Rational)
    (second : Item → Rational → Canonical) (admitted : ∀ item, (programs item).Admits (second item))
    (error : Item → Rational)
    (coefficientError : ∀ item time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (coefficient (map item time) * (⟨tangent item time, 0⟩ : Canonical) - second item time) ≤ error item)
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (scale totalError : Rational)
    (scaleOriginal : scale = (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      8 * (tangentBound item * source.errorScale + (programs item).errorScale))))
    (errorOriginal : totalError = 8 * (items.length : Rational) * Squares.coordinateSum (items.map error))
    (stage : Nat) :
    Norm.Basic.normSq (whole.geometric.sample stage - fold.geometric.sample stage) ≤
      quarterRadius scale stage + totalError := by
  have sourceSample : whole.geometric.sample stage = (source.model stage).integralSample :=
    congrArg (fun view : GeometricApproximation => view.sample stage) whole.geometric_original
  have targetSample := congrArg (fun view : GeometricApproximation => view.sample stage)
    (observedFold_geometric programs observations items fold)
  rewrite [sourceSample, targetSample, scaleOriginal, errorOriginal]
  exact chain_reparameterization_sample_le_sum_of_error sourceAdmitted programs items map tangent chain
    tangentBound displacementBound remainderBound second admitted error coefficientError inside
    tangentNonnegative remainderNonnegative tangent_le displacement remainder stage

/-- Complete a finite paid chain comparison with the actual saved whole and word controllers.

Original whole-cell admissions, true parameter jets and coefficient bounds
derive the finite sample estimate. The retained scalar summaries and their
factory equations keep the exact ordered count, source budgets and fixed
coefficient error. Three independent chronological starts enter the existing
comparison engine; no old head, observation, controller or fold is prepared.
-/
def chain_reparameterization_comparison_ofObservedFold
    {Item : Type} {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Item → RefinementProgram) (items : List Item)
    (map tangent : Item → Rational → Rational)
    (chain : Partition.Interval.Chain 0 1 (items.map (fun item => ⟨map item 0, map item 1⟩)))
    (tangentBound displacementBound remainderBound : Item → Rational)
    (second : Item → Rational → Canonical) (admitted : ∀ item, (programs item).Admits (second item))
    (error : Item → Rational)
    (coefficientError : ∀ item time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (coefficient (map item time) * (⟨tangent item time, 0⟩ : Canonical) - second item time) ≤ error item)
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (sourceOutput : CoherentNamed) (sourceOutputOriginal : sourceOutput = source.output)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (scale totalError : Rational) (scaleNonnegative : 0 ≤ scale)
    (scaleOriginal : scale = (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      8 * (tangentBound item * source.errorScale + (programs item).errorScale))))
    (errorOriginal : totalError = 8 * (items.length : Rational) * Squares.coordinateSum (items.map error))
    (epsilon : Rational) (positive : 0 < epsilon) (paid : totalError ≤ epsilon / 512)
    (sourceStart leftStart rightStart : Nat) :
    Equivalence.Comparison (Name.Sampling.approximation sourceOutput.name)
      (Name.Sampling.approximation fold.value.name) leftStart rightStart epsilon :=
  let sourceHead : whole.output = sourceOutput := whole.output_original.trans sourceOutputOriginal.symm
  let sourceCompared : Equivalence.NamedEquivalent sourceOutput.name
      whole.geometric.toApproximation.toNamed :=
    Eq.mp (congrArg (fun head : CoherentNamed => Equivalence.NamedEquivalent head.name
      whole.geometric.toApproximation.toNamed) sourceHead) whole.comparison
  Program.Comparison.outputs_comparison_of_sample_bound sourceOutput fold.value whole.geometric fold.geometric
    sourceCompared fold.relation scale scaleNonnegative totalError
    (chain_reparameterization_observed_sample_le_of_error sourceAdmitted programs items map tangent chain
      tangentBound displacementBound remainderBound second admitted error coefficientError inside
      tangentNonnegative remainderNonnegative tangent_le displacement remainder whole observations fold
      scale totalError scaleOriginal errorOriginal) epsilon positive paid sourceStart leftStart rightStart

/-- The complete finite comparison factory consumes both saved controllers and the original starts and summaries. -/
theorem chain_reparameterization_comparison_ofObservedFold_original
    {Item : Type} {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Item → RefinementProgram) (items : List Item)
    (map tangent : Item → Rational → Rational)
    (chain : Partition.Interval.Chain 0 1 (items.map (fun item => ⟨map item 0, map item 1⟩)))
    (tangentBound displacementBound remainderBound : Item → Rational)
    (second : Item → Rational → Canonical) (admitted : ∀ item, (programs item).Admits (second item))
    (error : Item → Rational)
    (coefficientError : ∀ item time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (coefficient (map item time) * (⟨tangent item time, 0⟩ : Canonical) - second item time) ≤ error item)
    (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
    (tangentNonnegative : ∀ item, 0 ≤ tangentBound item) (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
    (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
    (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
    (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)
    (sourceOutput : CoherentNamed) (sourceOutputOriginal : sourceOutput = source.output)
    (whole : source.Observation) (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items)
    (scale totalError : Rational) (scaleNonnegative : 0 ≤ scale)
    (scaleOriginal : scale = (items.length : Rational) * Squares.coordinateSum (items.map (fun item =>
      8 * (tangentBound item * source.errorScale + (programs item).errorScale))))
    (errorOriginal : totalError = 8 * (items.length : Rational) * Squares.coordinateSum (items.map error))
    (epsilon : Rational) (positive : 0 < epsilon) (paid : totalError ≤ epsilon / 512)
    (sourceStart leftStart rightStart : Nat) :
    chain_reparameterization_comparison_ofObservedFold sourceAdmitted programs items map tangent chain
      tangentBound displacementBound remainderBound second admitted error coefficientError inside
      tangentNonnegative remainderNonnegative tangent_le displacement remainder
      sourceOutput sourceOutputOriginal whole observations fold scale totalError scaleNonnegative
      scaleOriginal errorOriginal epsilon positive paid sourceStart leftStart rightStart =
    (let sourceHead : whole.output = sourceOutput := whole.output_original.trans sourceOutputOriginal.symm
  let sourceCompared : Equivalence.NamedEquivalent sourceOutput.name
      whole.geometric.toApproximation.toNamed :=
    Eq.mp (congrArg (fun head : CoherentNamed => Equivalence.NamedEquivalent head.name
      whole.geometric.toApproximation.toNamed) sourceHead) whole.comparison
  Program.Comparison.outputs_comparison_of_sample_bound sourceOutput fold.value whole.geometric fold.geometric
    sourceCompared fold.relation scale scaleNonnegative totalError
    (chain_reparameterization_observed_sample_le_of_error sourceAdmitted programs items map tangent chain
      tangentBound displacementBound remainderBound second admitted error coefficientError inside
      tangentNonnegative remainderNonnegative tangent_le displacement remainder whole observations fold
      scale totalError scaleOriginal errorOriginal) epsilon positive paid sourceStart leftStart rightStart) := by rfl

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (geometricExact_equivalent_exact)

section ClosedChains

variable {Item : Type} {source : RefinementProgram} {coefficient : Rational → Canonical}
variable (sourceAdmitted : source.Admits coefficient) (programs : Item → RefinementProgram) (items : List Item)
variable (map tangent : Item → Rational → Rational) {endpoint : Rational}
variable (chain : Partition.Interval.Chain endpoint endpoint (items.map (fun item => ⟨map item 0, map item 1⟩)))
variable (tangentBound displacementBound remainderBound : Item → Rational)
variable (admitted : ∀ item, (programs item).Admits (fun time => coefficient (map item time) *
  (⟨tangent item time, 0⟩ : Canonical)))
variable (inside : ∀ item time, 0 ≤ time → time ≤ 1 → 0 ≤ map item time ∧ map item time ≤ 1)
variable (tangentNonnegative : ∀ item, 0 ≤ tangentBound item)
variable (remainderNonnegative : ∀ item, 0 ≤ remainderBound item)
variable (tangent_le : ∀ item time, 0 ≤ time → time ≤ 1 → tangent item time ^ 2 ≤ tangentBound item)
variable (displacement : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map item x - map item y) ^ 2 ≤ displacementBound item * (x - y) ^ 2)
variable (remainder : ∀ item x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map item x - map item y - tangent item y * (x - y)) ^ 2 ≤ remainderBound item * (x - y) ^ 4)

include sourceAdmitted chain admitted inside tangentNonnegative remainderNonnegative tangent_le displacement remainder

/-- A genuine closed parameter chain cancels the same finite source-cell primitive at its retained common endpoint.

Each original programme keeps its own admission and actual parameter jet.
The original ordered primitive telescope pays the complete word sample;
no period, winding or output identity is an assumption.
-/
theorem closed_chain_reparameterization_sample_le (stage : Nat) :
    Norm.Basic.normSq ((geometricSum (items.map programs)).sample stage) ≤
      quarterRadius (reparameterizationScale source.errorScale programs tangentBound items) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have actual := chain_cell_sample_le programs map tangent tangentBound displacementBound remainderBound admitted
    inside tangentNonnegative remainderNonnegative tangent_le displacement remainder stage sourceCell sourceOriginal
    sourcePaid items chain
  dsimp only at actual
  rewrite [Basic.sub_self, Basic.zero_sub, Norm.Basic.normSq_neg] at actual
  exact actual

/-- Adopt the same ordered observations and fold through the genuine closed primitive estimate to coherent zero.

The original whole-cell source supplies only its paid primitive. Each
saved output, geometric stream and fold controller is consumed unchanged;
no programme, observation or replacement word is prepared.
-/
def closed_chain_reparameterization_output_zero_ofObservedFold
    (observations : ∀ item, (programs item).Observation)
    (fold : Sum.ObservedFold (fun item => (observations item).output)
      (fun item => (observations item).geometric) items) :
    Equivalence.NamedEquivalent fold.value.name (CoherentNamed.Coherence.exact 0).name := by
  let scale := reparameterizationScale source.errorScale programs tangentBound items
  have nonnegative : 0 ≤ scale := reparameterizationScale_nonneg source.errorScale source.errorScale_nonneg
    programs tangentBound tangentNonnegative items
  have paid (stage : Nat) : Norm.Basic.normSq
      (fold.geometric.sample stage - (GeometricApproximation.exact 0).sample stage) ≤ quarterRadius scale stage := by
    rewrite [GeometricApproximation.exact_sample, Basic.sub_zero,
      observedFold_geometric programs observations items fold]
    exact closed_chain_reparameterization_sample_le sourceAdmitted programs items map tangent chain
      tangentBound displacementBound remainderBound admitted inside tangentNonnegative remainderNonnegative
      tangent_le displacement remainder stage
  let compared := Program.Comparison.geometricNamed_equivalent_of_samples_close fold.geometric
    (GeometricApproximation.exact 0) scale nonnegative paid
  exact fold.relation.trans (compared.trans (geometricExact_equivalent_exact 0))

end ClosedChains

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits
