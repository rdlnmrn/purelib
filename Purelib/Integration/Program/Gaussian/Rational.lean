module

public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.RationalFunctions.Ascending.Rational.Arithmetic
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
public import Purelib.Polynomial.Ascending.Rational.Reciprocal
public import Purelib.Polynomial.Ascending.Rational.Integral
public import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Basic
public import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Integral
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

import Purelib.Polynomial.Ascending.Rational.Reciprocal.Integer

/-!
# Admitted rational sources from retained finite reciprocal polynomials

Actual positive denominator bounds construct a finite contraction schedule.
Each stage retains its original polynomial singleton cell. Whole-cell residual
bounds and finite primitive estimates certify the original refinement program.
-/

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Geometric
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.RationalFunctions.Ascending.Rational.Basic renaming RationalPolynomial → RationalExpression
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Read the actual displaced coefficient of the same retained cell at the supplied unit parameter. -/
private def cellCoefficient (cell : CellModel) (time : Rational) : Canonical :=
  cell.displacement * Gaussian.Evaluation.eval cell.polynomial ⟨time, 0⟩

/-- Whole-cell errors give the original finite polynomial cells their sample movement and center bounds. -/
public def fromCells (cells : Nat → CellModel) (coefficient : Rational → Canonical)
    (bound : Rational) (nonnegative : 0 ≤ bound)
    (allowances : ∀ stage, (cells stage).weightedAllowance = quarterRadius bound (stage + 1))
    (errors : ∀ stage time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq ((cells stage).displacement *
        Gaussian.Evaluation.eval (cells stage).polynomial ⟨time, 0⟩ - coefficient time) ≤
          quarterRadius bound (stage + 1))
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq (coefficient time) ≤ bound) :
    RefinementProgram where
  model := fun stage => ⟨[cells stage]⟩
  errorScale := 4 * bound
  errorScale_nonneg := Arithmetic.mul_nonneg_direct (by decide) nonnegative
  modelAllowance_le := by
    intro stage
    rewrite [PathModel.singleton_aggregateAllowance, allowances]
    exact (quarterRadius_antitone nonnegative (Nat.le_succ stage)).trans
      (quarterRadius_scale_mono
        ((show bound = 1 * bound from (Fraction.Field.one_mul _).symm).trans_le
          (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 4) nonnegative)) stage)
  later_close := by
    intro earlier later order
    have uniform := (cells later).integralSample_signed_normSq_le (cells earlier) 1 (by decide)
      (4 * quarterRadius bound (earlier + 1)) (by
        intro time lower upper
        rewrite [Gaussian.Basic.one_mul]
        have left := (errors later time lower upper).trans
          (quarterRadius_antitone nonnegative (Nat.succ_le_succ order))
        have right := (Norm.Bounds.normSq_sub_symm _ _).trans_le (errors earlier time lower upper)
        exact (Norm.Bounds.normSq_sub_le_via _ (coefficient time) _).trans
          ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct left right)
            (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)))
    rewrite [Gaussian.Basic.one_mul] at uniform
    rewrite [← Norm.Basic.normSq_eq_canonical]
    change Norm.Basic.normSq ((PathModel.mk [cells later]).integralSample -
      (PathModel.mk [cells earlier]).integralSample) ≤ _
    rewrite [PathModel.singleton_integralSample, PathModel.singleton_integralSample]
    have shift : 2 * (4 * quarterRadius bound (earlier + 1)) = quarterRadius (2 * bound) earlier := by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, pow_succ]
      generalize (1 / 4 : Rational) ^ earlier = retainedPower
      calc
        _ = (2 * bound * retainedPower) * (4 * (1 / 4)) := by ring1
        _ = _ := by rewrite [show (4 : Rational) * (1 / 4) = 1 by decide, Fraction.Field.mul_one_direct]; rfl
    exact uniform.trans (shift.trans_le (quarterRadius_scale_mono
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (2 : Rational) ≤ 4) nonnegative) earlier))
  centerBound := 8 * bound
  centerBound_nonneg := Arithmetic.mul_nonneg_direct (by decide) nonnegative
  sample_bounded := by
    intro stage
    have uniform := (cells stage).integralSample_normSq_le (4 * bound) (by
      intro time lower upper
      have error := (errors stage time lower upper).trans (quarterRadius_le_scale nonnegative _)
      have source := bounded time lower upper
      have triangle := Norm.Bounds.normSq_sub_le_via (cellCoefficient (cells stage) time) (coefficient time) 0
      rewrite [Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at triangle
      have paid : Norm.Basic.normSq (cellCoefficient (cells stage) time) ≤ 4 * bound :=
        triangle.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct error source) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))
      rewrite [Norm.Basic.normSq_eq_canonical] at paid
      exact paid)
    change Canonical.normSq (PathModel.mk [cells stage]).integralSample ≤ _
    rewrite [PathModel.singleton_integralSample]
    exact uniform.trans_eq (by ring1)

/-- The retained original cell is the entire singleton model of its actual source stage. -/
private theorem fromCells_model_proof (cells : Nat → CellModel) (coefficient : Rational → Canonical)
    (bound : Rational) (nonnegative : 0 ≤ bound)
    (allowances : ∀ stage, (cells stage).weightedAllowance = quarterRadius bound (stage + 1))
    (errors : ∀ stage time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq ((cells stage).displacement *
        Gaussian.Evaluation.eval (cells stage).polynomial ⟨time, 0⟩ - coefficient time) ≤
          quarterRadius bound (stage + 1))
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq (coefficient time) ≤ bound)
    (stage : Nat) :
    ((fromCells cells coefficient bound nonnegative allowances errors bounded).model stage) = ⟨[cells stage]⟩ := rfl

/-- Read the same complete original singleton model without reconstructing a source cell. -/
public theorem fromCells_model (cells : Nat → CellModel) (coefficient : Rational → Canonical)
    (bound : Rational) (nonnegative : 0 ≤ bound)
    (allowances : ∀ stage, (cells stage).weightedAllowance = quarterRadius bound (stage + 1))
    (errors : ∀ stage time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq ((cells stage).displacement *
        Gaussian.Evaluation.eval (cells stage).polynomial ⟨time, 0⟩ - coefficient time) ≤
          quarterRadius bound (stage + 1))
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq (coefficient time) ≤ bound)
    (stage : Nat) :
    ((fromCells cells coefficient bound nonnegative allowances errors bounded).model stage) = ⟨[cells stage]⟩ :=
  fromCells_model_proof cells coefficient bound nonnegative allowances errors bounded stage

/-- The original cell constructor retains its actual program-radius scale independently of cell-stage cache choice. -/
private theorem fromCells_errorScale_proof (cells : Nat → CellModel) (coefficient : Rational → Canonical)
    (bound : Rational) (nonnegative : 0 ≤ bound)
    (allowances : ∀ stage, (cells stage).weightedAllowance = quarterRadius bound (stage + 1))
    (errors : ∀ stage time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq ((cells stage).displacement *
        Gaussian.Evaluation.eval (cells stage).polynomial ⟨time, 0⟩ - coefficient time) ≤
          quarterRadius bound (stage + 1))
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq (coefficient time) ≤ bound) :
    (fromCells cells coefficient bound nonnegative allowances errors bounded).errorScale = 4 * bound := rfl

/-- The original cell constructor keeps its exact program-radius scale. -/
public theorem fromCells_errorScale (cells : Nat → CellModel) (coefficient : Rational → Canonical)
    (bound : Rational) (nonnegative : 0 ≤ bound)
    (allowances : ∀ stage, (cells stage).weightedAllowance = quarterRadius bound (stage + 1))
    (errors : ∀ stage time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq ((cells stage).displacement *
        Gaussian.Evaluation.eval (cells stage).polynomial ⟨time, 0⟩ - coefficient time) ≤
          quarterRadius bound (stage + 1))
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq (coefficient time) ≤ bound) :
    (fromCells cells coefficient bound nonnegative allowances errors bounded).errorScale = 4 * bound :=
  fromCells_errorScale_proof cells coefficient bound nonnegative allowances errors bounded

/-- The same supplied cells and their whole-cell payments certify admission of that original coefficient. -/
public theorem fromCells_admits (cells : Nat → CellModel) (coefficient : Rational → Canonical)
    (bound : Rational) (nonnegative : 0 ≤ bound)
    (allowances : ∀ stage, (cells stage).weightedAllowance = quarterRadius bound (stage + 1))
    (errors : ∀ stage time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq ((cells stage).displacement *
        Gaussian.Evaluation.eval (cells stage).polynomial ⟨time, 0⟩ - coefficient time) ≤
          quarterRadius bound (stage + 1))
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq (coefficient time) ≤ bound) :
    (fromCells cells coefficient bound nonnegative allowances errors bounded).Admits coefficient := by
  intro stage
  refine ⟨cells stage, rfl, ?_⟩
  intro time lower upper
  rewrite [allowances]
  exact errors stage time lower upper

public section

/-- Whole-unit-interval scalar bounds for the numerator and positive denominator of the same original quotient. -/
abbrev RationalBounds (expression : RationalExpression) (lower upper numeratorBound : Rational) : Prop :=
  0 < lower ∧ 0 ≤ numeratorBound ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
    lower ≤ Rational.Evaluation.scalarEval time expression.denominator ∧
      Rational.Evaluation.scalarEval time expression.denominator ≤ upper ∧
      (Rational.Evaluation.scalarEval time expression.numerator) ^ 2 ≤ numeratorBound

namespace RationalBounds

/-- Genuine raw-denominator and squared-numerator bounds pay the actual rational sum expression.

The positive floors and upper bounds concern the original raw scalar
denominators. Their actual product is retained; the new squared numerator
payment accounts for both original cross-products and their two occurrences.
No cancelled quotient or desired source equality replaces these bounds.
-/
theorem add {first second : RationalExpression} {firstLower firstUpper firstNumerator : Rational}
    {secondLower secondUpper secondNumerator : Rational}
    (firstBounds : RationalBounds first firstLower firstUpper firstNumerator)
    (secondBounds : RationalBounds second secondLower secondUpper secondNumerator) :
    RationalBounds (first.add second) (firstLower * secondLower) (firstUpper * secondUpper)
      (2 * (firstNumerator * secondUpper ^ 2 + secondNumerator * firstUpper ^ 2)) := by
  refine ⟨Arithmetic.mul_pos_direct firstBounds.1 secondBounds.1, ?_, ?_⟩
  · have total := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct firstBounds.2.1 (Arithmetic.sq_nonneg_direct secondUpper))
      (Arithmetic.mul_nonneg_direct secondBounds.2.1 (Arithmetic.sq_nonneg_direct firstUpper))
    exact Arithmetic.mul_nonneg_direct (by decide) total
  · intro time lower upper
    have firstAt := firstBounds.2.2 time lower upper
    have secondAt := secondBounds.2.2 time lower upper
    have firstNonnegative := firstBounds.1.le.trans firstAt.1
    have secondNonnegative := secondBounds.1.le.trans secondAt.1
    change _ ≤ Rational.Evaluation.scalarEval time (Rational.Basic.mul _ _) ∧
      Rational.Evaluation.scalarEval time (Rational.Basic.mul _ _) ≤ _ ∧
      (Rational.Evaluation.scalarEval time (Rational.Basic.add _ _)) ^ 2 ≤ _
    rewrite [Rational.Evaluation.scalarEval_mul, Rational.Evaluation.scalarEval_add,
      Rational.Evaluation.scalarEval_mul, Rational.Evaluation.scalarEval_mul]
    refine ⟨Arithmetic.mul_le_mul_direct firstAt.1 secondAt.1 secondBounds.1.le firstNonnegative,
      Arithmetic.mul_le_mul_direct firstAt.2.1 secondAt.2.1 secondNonnegative
        (firstNonnegative.trans firstAt.2.1), ?_⟩
    have firstProduct := Arithmetic.mul_le_mul_direct firstAt.2.2
      (Arithmetic.pow_le_pow_direct secondNonnegative secondAt.2.1 2)
      (Arithmetic.sq_nonneg_direct _) firstBounds.2.1
    have secondProduct := Arithmetic.mul_le_mul_direct secondAt.2.2
      (Arithmetic.pow_le_pow_direct firstNonnegative firstAt.2.1 2)
      (Arithmetic.sq_nonneg_direct _) secondBounds.2.1
    have squareProduct (left right : Rational) : (left * right) ^ 2 = left ^ 2 * right ^ 2 := by ring1
    have sum := Purelib.Data.Rat.Bounds.Square.add_sq_le_two
      (Rational.Evaluation.scalarEval time first.numerator * Rational.Evaluation.scalarEval time second.denominator)
      (Rational.Evaluation.scalarEval time second.numerator * Rational.Evaluation.scalarEval time first.denominator)
    rewrite [squareProduct, squareProduct] at sum
    exact sum.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstProduct secondProduct) (by decide))

/-- Genuine squared-denominator bounds admit the actual squared-denominator realization of either original sign.

The retained numerator product has squared bound `numeratorBound * upper`.
Every bound concerns the original finite tables on the same whole unit cell;
no pointwise domain witness is promoted to a uniform clearance.
-/
theorem squareDenominator (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (positive : 0 < lower) (nonnegative : 0 ≤ numeratorBound)
    (bounds : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      lower ≤ (Rational.Evaluation.scalarEval time expression.denominator) ^ 2 ∧
        (Rational.Evaluation.scalarEval time expression.denominator) ^ 2 ≤ upper ∧
        (Rational.Evaluation.scalarEval time expression.numerator) ^ 2 ≤ numeratorBound) :
    RationalBounds expression.squareDenominator lower upper (numeratorBound * upper) := by
  have upperNonnegative : 0 ≤ upper :=
    (Arithmetic.sq_nonneg_direct _).trans (bounds 0 (by decide) (by decide)).2.1
  refine ⟨positive, Arithmetic.mul_nonneg_direct nonnegative upperNonnegative, ?_⟩
  intro time timeLower timeUpper
  have actual := bounds time timeLower timeUpper
  rewrite [(expression.squareDenominator_tables).1, (expression.squareDenominator_tables).2,
    Rational.Evaluation.scalarEval_mul, Rational.Evaluation.scalarEval_mul]
  refine ⟨?_, ?_, ?_⟩
  · exact actual.1.trans_eq (by ring1)
  · exact (show Rational.Evaluation.scalarEval time expression.denominator *
        Rational.Evaluation.scalarEval time expression.denominator =
        (Rational.Evaluation.scalarEval time expression.denominator) ^ 2 by ring1).trans_le actual.2.1
  · exact (show (Rational.Evaluation.scalarEval time expression.numerator *
        Rational.Evaluation.scalarEval time expression.denominator) ^ 2 =
        (Rational.Evaluation.scalarEval time expression.numerator) ^ 2 *
          (Rational.Evaluation.scalarEval time expression.denominator) ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct actual.2.2 actual.2.1 (Arithmetic.sq_nonneg_direct _) nonnegative)

end RationalBounds

/-- Construct the actual unit cell from its supplied scaled numerator, residual, block and original error bound. -/
def rationalCell (scaledNumerator residual : ScalarPolynomial) (block : Nat) (bound : Rational)
    (nonnegative : 0 ≤ bound) (stage : Nat) : CellModel :=
  let polynomial := Rational.Reciprocal.quotientPrefixInteger scaledNumerator residual (block * (stage + 1))
  let embedded := Gaussian.RationalEmbedding.Basic.ofRational polynomial
  { start := 0
    finish := 1
    polynomial := embedded
    localAllowance := quarterRadius bound (stage + 1)
    localAllowance_nonneg := quarterRadius_nonneg nonnegative _
    observations := [] }

/-- The retained unit cell's polynomial is the original embedding of the same finite quotient prefix. -/
private theorem rationalCell_polynomial_proof (scaledNumerator residual : ScalarPolynomial) (block : Nat)
    (bound : Rational) (nonnegative : 0 ≤ bound) (stage : Nat) :
    (rationalCell scaledNumerator residual block bound nonnegative stage).polynomial =
      Gaussian.RationalEmbedding.Basic.ofRational
        (Rational.Reciprocal.quotientPrefix scaledNumerator
          (Rational.Reciprocal.powerAndSum residual (block * (stage + 1)))) := by
  unfold rationalCell
  rewrite [Rational.Reciprocal.quotientPrefixInteger_eq]
  rfl

/-- Read the actual embedded quotient table retained by the same original unit cell. -/
theorem rationalCell_polynomial (scaledNumerator residual : ScalarPolynomial) (block : Nat)
    (bound : Rational) (nonnegative : 0 ≤ bound) (stage : Nat) :
    (rationalCell scaledNumerator residual block bound nonnegative stage).polynomial =
      Gaussian.RationalEmbedding.Basic.ofRational
        (Rational.Reciprocal.quotientPrefix scaledNumerator
          (Rational.Reciprocal.powerAndSum residual (block * (stage + 1)))) :=
  rationalCell_polynomial_proof scaledNumerator residual block bound nonnegative stage

/-- The original constructed cell retains its genuine unit displacement. -/
theorem rationalCell_displacement (scaledNumerator residual : ScalarPolynomial) (block : Nat) (bound : Rational)
    (nonnegative : 0 ≤ bound) (stage : Nat) :
    (rationalCell scaledNumerator residual block bound nonnegative stage).displacement = 1 :=
  Gaussian.Basic.sub_zero 1

/-- The original supplied unit cell reads the finite rational primitive of its actual retained quotient prefix.

The same scaled numerator, residual, block and stage determine its original
polynomial cache. The Gaussian embedding integral law identifies the actual
cell sample without constructing another cell or evaluating any producer.
-/
theorem rationalCell_integralSample (scaledNumerator residual : ScalarPolynomial) (block : Nat)
    (bound : Rational) (nonnegative : 0 ≤ bound) (stage : Nat) :
    (rationalCell scaledNumerator residual block bound nonnegative stage).integralSample =
      Purelib.Polynomial.Ascending.Rational.Integral.definiteIntegral
        (Rational.Reciprocal.quotientPrefix scaledNumerator
          (Rational.Reciprocal.powerAndSum residual (block * (stage + 1)))) 0 1 := by
  dsimp only [CellModel.integralSample]
  rewrite [rationalCell_displacement, rationalCell_polynomial, Gaussian.Basic.one_mul,
    Gaussian.RationalEmbedding.Integral.definiteIntegral_ofRational]
  rfl
/-- The same retained unit cell pays exactly its original scheduled local allowance. -/
theorem rationalCell_allowance (scaledNumerator residual : ScalarPolynomial) (block : Nat) (bound : Rational)
    (nonnegative : 0 ≤ bound) (stage : Nat) :
    (rationalCell scaledNumerator residual block bound nonnegative stage).weightedAllowance =
      quarterRadius bound (stage + 1) := by
  dsimp only [CellModel.weightedAllowance]
  rewrite [rationalCell_displacement]
  change (1 : Rational) * quarterRadius bound (stage + 1) = _
  exact Fraction.Field.one_mul _

end

/-- The same constructed cell reads its original finite scalar quotient table on the real axis. -/
private theorem rationalCell_coefficient (scaledNumerator residual : ScalarPolynomial) (block : Nat) (bound : Rational)
    (nonnegative : 0 ≤ bound) (stage : Nat) (time : Rational) :
    cellCoefficient (rationalCell scaledNumerator residual block bound nonnegative stage) time =
      ⟨Rational.Evaluation.scalarEval time
        (Rational.Reciprocal.quotientPrefix scaledNumerator
          (Rational.Reciprocal.powerAndSum residual (block * (stage + 1)))) , 0⟩ := by
  dsimp only [cellCoefficient]
  rewrite [rationalCell_displacement, rationalCell_polynomial, Gaussian.Basic.one_mul]
  exact (Gaussian.RationalEmbedding.Evaluation.eval_ofRational _ _).trans
    (Rational.GaussianEvaluation.eval_scalar time _)

/-- The original positive denominator bounds bound the same actual scalar quotient throughout the cell. -/
private theorem rational_coefficient_bound (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (time : Rational)
    (start : 0 ≤ time) (finish : time ≤ 1) :
    Norm.Basic.normSq (expression.eval ⟨time, 0⟩) ≤ numeratorBound * (lower⁻¹) ^ 2 := by
  obtain ⟨denominatorLower, denominatorUpper, numeratorUpper⟩ := bounds.2.2 time start finish
  have positive := bounds.1.trans_le denominatorLower
  rewrite [expression.eval_scalar time positive.ne']
  change (Rational.Evaluation.scalarEval time expression.numerator /
    Rational.Evaluation.scalarEval time expression.denominator) ^ 2 + 0 ^ 2 ≤ _
  have inverse := Arithmetic.pow_le_pow_direct (Field.inv_pos_direct positive).le
    (Field.inv_le_inv_of_pos_direct bounds.1 denominatorLower) 2
  have bound := Arithmetic.mul_le_mul_direct numeratorUpper inverse
    (Arithmetic.sq_nonneg_direct _) bounds.2.1
  exact (show (Rational.Evaluation.scalarEval time expression.numerator /
      Rational.Evaluation.scalarEval time expression.denominator) ^ 2 + 0 ^ 2 =
      (Rational.Evaluation.scalarEval time expression.numerator) ^ 2 *
        ((Rational.Evaluation.scalarEval time expression.denominator)⁻¹) ^ 2 by
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1).trans_le bound

/-- The actual polynomial singleton residual obeys the bound derived from the same retained quotient tables. -/
private theorem rational_cell_error (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper)
    (stage : Nat) (time : Rational) (start : 0 ≤ time) (finish : time ≤ 1) :
    Norm.Basic.normSq (cellCoefficient
      (rationalCell scaledNumerator residual block (numeratorBound * (lower⁻¹) ^ 2)
        (Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct _)) stage) time -
          expression.eval ⟨time, 0⟩) ≤
      quarterRadius (numeratorBound * (lower⁻¹) ^ 2) (stage + 1) := by
  obtain ⟨denominatorLower, denominatorUpper, numeratorUpper⟩ := bounds.2.2 time start finish
  have positive := bounds.1.trans_le denominatorLower
  rewrite [rationalCell_coefficient, expression.eval_scalar time positive.ne']
  change (Rational.Evaluation.scalarEval time
      (Rational.Reciprocal.quotientPrefix scaledNumerator
        (Rational.Reciprocal.powerAndSum residual (block * (stage + 1)))) -
        Rational.Evaluation.scalarEval time expression.numerator /
          Rational.Evaluation.scalarEval time expression.denominator) ^ 2 + (0 - 0) ^ 2 ≤ _
  have exactError := Rational.Reciprocal.quotientPrefix_error expression.numerator expression.denominator
    upper reciprocal time reciprocal_eq scaledNumerator scaled_eq positive.ne' (block * (stage + 1))
    (Rational.Reciprocal.powerAndSum residual (block * (stage + 1))) (by rewrite [residual_eq]; rfl)
  rewrite [exactError, block_eq]
  have inverse := Contraction.inverse_residual_square_le lower upper
    (Rational.Evaluation.scalarEval time expression.denominator) bounds.1 denominatorLower denominatorUpper stage
  have multiplied := Arithmetic.mul_le_mul_direct numeratorUpper inverse
    (Arithmetic.sq_nonneg_direct _) bounds.2.1
  rewrite [quarterRadius_eq_mul_pow]
  exact (show (Rational.Evaluation.scalarEval time expression.numerator *
      (-(Rational.Evaluation.scalarEval time expression.denominator)⁻¹ *
        (1 - Rational.Evaluation.scalarEval time expression.denominator / upper) ^
          (Contraction.block lower upper * (stage + 1)))) ^ 2 + (0 - 0) ^ 2 =
      (Rational.Evaluation.scalarEval time expression.numerator) ^ 2 *
        (-(Rational.Evaluation.scalarEval time expression.denominator)⁻¹ *
          (1 - Rational.Evaluation.scalarEval time expression.denominator / upper) ^
            (Contraction.block lower upper * (stage + 1))) ^ 2 by
    generalize (1 - Rational.Evaluation.scalarEval time expression.denominator / upper) ^
      (Contraction.block lower upper * (stage + 1)) = retainedPower
    ring1).trans_le (multiplied.trans_eq (by
      generalize (1 / 4 : Rational) ^ (stage + 1) = retainedPower
      ring1))

public section

/-- Adopt the actual rational polynomial caches and derive its original refinement program from genuine cell bounds.

The supplied reciprocal, scaled numerator, residual and block are indexed by
literal original procedures. The original quotient and its same whole-cell
bounds determine every residual, sample discrepancy and center estimate.
-/
def ofRationalCaches (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) : RefinementProgram :=
  let bound := numeratorBound * (lower⁻¹) ^ 2
  have nonnegative := Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct lower⁻¹)
  let cells := rationalCell scaledNumerator residual block bound nonnegative
  fromCells cells (fun time => expression.eval ⟨time, 0⟩) bound nonnegative
    (rationalCell_allowance scaledNumerator residual block bound nonnegative)
    (rational_cell_error expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq)
    (rational_coefficient_bound expression lower upper numeratorBound bounds)

/-- The cache-adopting program retains exactly its constructed original singleton cell at each stage. -/
private theorem ofRationalCaches_model_proof (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) (stage : Nat) :
    (ofRationalCaches expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq).model stage =
        ⟨[rationalCell scaledNumerator residual block (numeratorBound * (lower⁻¹) ^ 2)
          (Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct _)) stage]⟩ := rfl

/-- Read the same original cache-adopting constructor through its retained field certificate. -/
theorem ofRationalCaches_model (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) (stage : Nat) :
    (ofRationalCaches expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq).model stage =
        ⟨[rationalCell scaledNumerator residual block (numeratorBound * (lower⁻¹) ^ 2)
          (Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct _)) stage]⟩
      := ofRationalCaches_model_proof expression lower upper numeratorBound reciprocal bounds reciprocal_eq
    scaledNumerator residual scaled_eq residual_eq block block_eq stage

/-- The original adopted program retains the error scale computed once from its actual numerator and lower bound. -/
private theorem ofRationalCaches_errorScale_proof (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) :
    (ofRationalCaches expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq).errorScale =
        4 * (numeratorBound * (lower⁻¹) ^ 2) := rfl

/-- Read the same original cache-adopting constructor through its retained field certificate. -/
theorem ofRationalCaches_errorScale (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) :
    (ofRationalCaches expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq).errorScale =
        4 * (numeratorBound * (lower⁻¹) ^ 2)
      := ofRationalCaches_errorScale_proof expression lower upper numeratorBound reciprocal bounds reciprocal_eq
    scaledNumerator residual scaled_eq residual_eq block block_eq

/-- Construct each actual reciprocal, polynomial residual and finite schedule once for the same original quotient. -/
def ofRational (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) : RefinementProgram :=
  let reciprocal := upper⁻¹
  let scaledNumerator := Rational.Basic.scale reciprocal expression.numerator
  let residual := Rational.Reciprocal.residual expression.denominator reciprocal
  let block := Contraction.block lower upper
  ofRationalCaches expression lower upper numeratorBound reciprocal bounds rfl
    scaledNumerator residual rfl rfl block rfl

/-- Literal cache-origin equations identify the adopted program with its original computing constructor. -/
private theorem ofRationalCaches_eq_proof (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) :
    (ofRationalCaches expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq) =
        ofRational expression lower upper numeratorBound bounds := by
  cases reciprocal_eq
  cases scaled_eq
  cases residual_eq
  cases block_eq
  rfl

/-- The same supplied rational caches produce the original program on all genuine whole-cell bounds.

The proof substitutes only the four literal cache equations. It preserves the
original program, finite cells and bounds without function extensionality or
reconstructing any executable cache.
-/
theorem ofRationalCaches_eq (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) :
    (ofRationalCaches expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq) =
        ofRational expression lower upper numeratorBound bounds :=
  ofRationalCaches_eq_proof expression lower upper numeratorBound reciprocal bounds reciprocal_eq
    scaledNumerator residual scaled_eq residual_eq block block_eq

/-- The computing constructor retains the same actual numerator and denominator-floor source error scale. -/
theorem ofRational_errorScale (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) :
    (ofRational expression lower upper numeratorBound bounds).errorScale =
      4 * (numeratorBound * (lower⁻¹) ^ 2) :=
  ofRationalCaches_errorScale expression lower upper numeratorBound upper⁻¹ bounds rfl _ _ rfl rfl _ rfl

/-- Read the original computing program's actual singleton cell through its retained finite quotient caches. -/
theorem ofRational_model (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (stage : Nat) :
    (ofRational expression lower upper numeratorBound bounds).model stage =
      ⟨[rationalCell (Rational.Basic.scale upper⁻¹ expression.numerator)
        (Rational.Reciprocal.residual expression.denominator upper⁻¹) (Contraction.block lower upper)
        (numeratorBound * (lower⁻¹) ^ 2)
        (Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct _)) stage]⟩ :=
  ofRationalCaches_model expression lower upper numeratorBound upper⁻¹ bounds rfl _ _ rfl rfl _ rfl stage

/-- The cache-adopting original program admits that same rational quotient on its genuine whole-cell domain. -/
theorem ofRationalCaches_admits (expression : RationalExpression)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal_eq : reciprocal = upper⁻¹)
    (scaledNumerator residual : ScalarPolynomial)
    (scaled_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (block_eq : block = Contraction.block lower upper) :
    (ofRationalCaches expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq).Admits (fun time => expression.eval ⟨time, 0⟩) :=
  fromCells_admits
    (rationalCell scaledNumerator residual block (numeratorBound * (lower⁻¹) ^ 2)
      (Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct _)))
    (fun time => expression.eval ⟨time, 0⟩) _
    (Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct _))
    (rationalCell_allowance scaledNumerator residual block _
      (Arithmetic.mul_nonneg_direct bounds.2.1 (Arithmetic.sq_nonneg_direct _)))
    (rational_cell_error expression lower upper numeratorBound reciprocal bounds reciprocal_eq
      scaledNumerator residual scaled_eq residual_eq block block_eq)
    (rational_coefficient_bound expression lower upper numeratorBound bounds)

/-- The computing constructor's original singleton polynomial stages admit their actual rational quotient. -/
theorem ofRational_admits (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) :
    (ofRational expression lower upper numeratorBound bounds).Admits (fun time => expression.eval ⟨time, 0⟩) :=
  ofRationalCaches_admits expression lower upper numeratorBound upper⁻¹ bounds rfl _ _ rfl rfl _ rfl

/-- Genuine normalized-source admission transports to the same original signed integrand on its actual domain.

The supplied program remains the original owner. Literal finite-table
normalization and its actual whole-cell domain identify its coefficient;
this operation constructs no program, model or approximation cache.
-/
theorem Admits.squareDenominator {program : RefinementProgram} {source expression : RationalExpression}
    (actual : program.Admits (fun time => expression.eval ⟨time, 0⟩))
    (original : expression = source.squareDenominator)
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → expression.Defined ⟨time, 0⟩) :
    program.Admits (fun time => source.eval ⟨time, 0⟩) := by
  apply actual.congr
  intro time lower upper
  have domain := defined time lower upper
  rewrite [original] at domain ⊢
  exact source.squareDenominator_eval _ ((source.squareDenominator_defined_iff _).mp domain)

set_option genInjectivity false in
/-- Exact cache-origin and constructor-provenance equations for a retained rational source. -/
structure RationalSourceLaws (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal : Rational)
    (scaledNumerator residual : ScalarPolynomial) (block : Nat) (program : RefinementProgram) : Prop where
  /-- The retained reciprocal has its exact original upper-bound provenance. -/
  reciprocal_eq : reciprocal = upper⁻¹
  /-- The retained scaled numerator belongs to the same original reciprocal and expression. -/
  scaledNumerator_eq : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator
  /-- The retained residual belongs to the same original denominator and reciprocal. -/
  residual_eq : residual = Rational.Reciprocal.residual expression.denominator reciprocal
  /-- The retained schedule is the same original bound-derived contraction block. -/
  block_eq : block = Contraction.block lower upper
  /-- The retained actual program has its exact original constructor and cache provenance. -/
  program_eq : program = ofRationalCaches expression lower upper numeratorBound reciprocal bounds
    reciprocal_eq scaledNumerator residual scaledNumerator_eq residual_eq block block_eq

set_option genInjectivity false in
/-- Exact retained quotient bounds and the original reciprocal-program construction caches.

The existing rational expression and genuine whole-cell bounds remain
indices. The structure stores the actual reciprocal, scaled numerator,
residual, contraction schedule and already-built program with their
original constructor equations in `laws`. No affine map or replacement
expression is introduced.
-/
structure RationalSource (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) where
  /-- The same retained upper-bound reciprocal. -/
  reciprocal : Rational
  /-- The same retained scaled numerator coefficient table. -/
  scaledNumerator : ScalarPolynomial
  /-- The same original finite reciprocal residual table. -/
  residual : ScalarPolynomial
  /-- The same retained contraction schedule. -/
  block : Nat
  /-- The already-built actual program without executing any source factory. -/
  program : RefinementProgram
  /-- Exact cache-origin and constructor-provenance equations for the retained caches. -/
  laws : RationalSourceLaws expression lower upper numeratorBound bounds reciprocal scaledNumerator residual
    block program

namespace RationalSource

variable {expression : RationalExpression} {lower upper numeratorBound : Rational}
    {bounds : RationalBounds expression lower upper numeratorBound}

/-- The retained reciprocal has its exact original upper-bound provenance. -/
theorem reciprocal_original (source : RationalSource expression lower upper numeratorBound bounds) :
    source.reciprocal = upper⁻¹ :=
  source.laws.reciprocal_eq

/-- The retained scaled numerator belongs to the same original reciprocal and expression. -/
theorem scaledNumerator_original (source : RationalSource expression lower upper numeratorBound bounds) :
    source.scaledNumerator = Rational.Basic.scale source.reciprocal expression.numerator :=
  source.laws.scaledNumerator_eq

/-- The retained residual belongs to the same original denominator and reciprocal. -/
theorem residual_original (source : RationalSource expression lower upper numeratorBound bounds) :
    source.residual = Rational.Reciprocal.residual expression.denominator source.reciprocal :=
  source.laws.residual_eq

/-- The retained schedule is the same original bound-derived contraction block. -/
theorem block_original (source : RationalSource expression lower upper numeratorBound bounds) :
    source.block = Contraction.block lower upper :=
  source.laws.block_eq

/-- The retained actual program has its exact original constructor and cache provenance. -/
theorem program_original (source : RationalSource expression lower upper numeratorBound bounds) :
    source.program = ofRationalCaches expression lower upper numeratorBound source.reciprocal bounds
      source.reciprocal_original source.scaledNumerator source.residual source.scaledNumerator_original
      source.residual_original source.block source.block_original :=
  source.laws.program_eq

/-- Adopt supplied original quotient caches and their already-built actual program once.

Every argument remains the supplied original object. Only the exact record
view is formed; the original constructor equation is genuine evidence,
not an instruction to execute that constructor again.
-/
def ofCaches (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal : Rational)
    (reciprocalOriginal : reciprocal = upper⁻¹) (scaledNumerator residual : ScalarPolynomial)
    (scaledOriginal : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper) (program : RefinementProgram)
    (programOriginal : program = ofRationalCaches expression lower upper numeratorBound reciprocal bounds
      reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal) :
    RationalSource expression lower upper numeratorBound bounds :=
  ⟨reciprocal, scaledNumerator, residual, block, program,
    ⟨reciprocalOriginal, scaledOriginal, residualOriginal, blockOriginal, programOriginal⟩⟩

/-- The opaque cache adopter retains the actual supplied program before any public projection. -/
private theorem ofCaches_program_proof (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal : Rational)
    (reciprocalOriginal : reciprocal = upper⁻¹) (scaledNumerator residual : ScalarPolynomial)
    (scaledOriginal : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper) (program : RefinementProgram)
    (programOriginal : program = ofRationalCaches expression lower upper numeratorBound reciprocal bounds
      reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal) :
    (ofCaches expression lower upper numeratorBound bounds reciprocal reciprocalOriginal scaledNumerator residual
      scaledOriginal residualOriginal block blockOriginal program programOriginal).program = program := rfl

/-- Cache adoption returns the complete original supplied actual program. -/
theorem ofCaches_program (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal : Rational)
    (reciprocalOriginal : reciprocal = upper⁻¹) (scaledNumerator residual : ScalarPolynomial)
    (scaledOriginal : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper) (program : RefinementProgram)
    (programOriginal : program = ofRationalCaches expression lower upper numeratorBound reciprocal bounds
      reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal) :
    (ofCaches expression lower upper numeratorBound bounds reciprocal reciprocalOriginal scaledNumerator residual
      scaledOriginal residualOriginal block blockOriginal program programOriginal).program = program :=
  ofCaches_program_proof expression lower upper numeratorBound bounds reciprocal reciprocalOriginal
    scaledNumerator residual scaledOriginal residualOriginal block blockOriginal program programOriginal

/-- The supplied cache fields retain their exact original values through adoption. -/
private theorem ofCaches_original_proof (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal : Rational)
    (reciprocalOriginal : reciprocal = upper⁻¹) (scaledNumerator residual : ScalarPolynomial)
    (scaledOriginal : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper) (program : RefinementProgram)
    (programOriginal : program = ofRationalCaches expression lower upper numeratorBound reciprocal bounds
      reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal) :
    let actual := ofCaches expression lower upper numeratorBound bounds reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal program programOriginal
    actual.reciprocal = reciprocal ∧ actual.scaledNumerator = scaledNumerator ∧ actual.residual = residual ∧
      actual.block = block ∧ actual.program = program := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact ofCaches_program_proof expression lower upper numeratorBound bounds reciprocal reciprocalOriginal
    scaledNumerator residual scaledOriginal residualOriginal block blockOriginal program programOriginal

/-- Cache adoption preserves all five supplied original runtime fields. -/
theorem ofCaches_original (expression : RationalExpression) (lower upper numeratorBound : Rational)
    (bounds : RationalBounds expression lower upper numeratorBound) (reciprocal : Rational)
    (reciprocalOriginal : reciprocal = upper⁻¹) (scaledNumerator residual : ScalarPolynomial)
    (scaledOriginal : scaledNumerator = Rational.Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Rational.Reciprocal.residual expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper) (program : RefinementProgram)
    (programOriginal : program = ofRationalCaches expression lower upper numeratorBound reciprocal bounds
      reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal) :
    let actual := ofCaches expression lower upper numeratorBound bounds reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal program programOriginal
    actual.reciprocal = reciprocal ∧ actual.scaledNumerator = scaledNumerator ∧ actual.residual = residual ∧
      actual.block = block ∧ actual.program = program :=
  ofCaches_original_proof expression lower upper numeratorBound bounds reciprocal reciprocalOriginal
    scaledNumerator residual scaledOriginal residualOriginal block blockOriginal program programOriginal

/-- Genuine original whole-cell quotient bounds admit the same retained program's rational coefficient. -/
theorem admitted (source : RationalSource expression lower upper numeratorBound bounds) :
    source.program.Admits (fun time => expression.eval ⟨time, 0⟩) := by
  rewrite [source.program_original]
  exact ofRationalCaches_admits expression lower upper numeratorBound source.reciprocal bounds
    source.reciprocal_original source.scaledNumerator source.residual source.scaledNumerator_original
      source.residual_original source.block source.block_original

end RationalSource

end

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
