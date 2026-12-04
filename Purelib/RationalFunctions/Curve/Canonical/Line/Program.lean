module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Integration.Program.Gaussian.Rational
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original affine turning coefficients and admitted rational programs

The original endpoint and interval data construct a constant numerator and
positive quadratic denominator. Actual supplied curve preparations provide
the point and genuine quotient tangent readbacks. Whole-cell norm bounds
then certify the original rational source program, without a desired
coefficient identity or admission as an input.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Construct the original rational turning coefficient on the actual affine segment and oriented interval.

Both original affine coordinate tables are computed once, followed by their
squares and the same parameter-weighted denominator. The numerator is the
actual interval width times the original endpoint determinant.
-/
def turningExpression (start finish : Canonical) (parameter first last : Rational) : RationalPolynomial :=
  let width := last - first
  let horizontal := Basic.linear (start.re + first * (finish.re - start.re)) (width * (finish.re - start.re))
  let vertical := Basic.linear (start.im + first * (finish.im - start.im)) (width * (finish.im - start.im))
  let numerator := Basic.constant (width * (start.re * finish.im - start.im * finish.re))
  let horizontalSquare := Basic.pow horizontal 2
  let verticalSquare := Basic.pow vertical 2
  let denominator := Basic.add horizontalSquare (Basic.scale parameter verticalSquare)
  ⟨numerator, denominator⟩

/-- The original constructed expression retains its actual constant endpoint-determinant numerator. -/
private theorem turningExpression_numerator_proof (start finish : Canonical) (parameter first last : Rational) :
    (turningExpression start finish parameter first last).numerator =
      Basic.constant ((last - first) * (start.re * finish.im - start.im * finish.re)) := rfl

/-- Read the constant numerator retained by the same original affine turning expression. -/
theorem turningExpression_numerator (start finish : Canonical) (parameter first last : Rational) :
    (turningExpression start finish parameter first last).numerator =
      Basic.constant ((last - first) * (start.re * finish.im - start.im * finish.re)) :=
  turningExpression_numerator_proof start finish parameter first last

/-- The same original expression retains the actual squared affine coordinate tables and original parameter. -/
private theorem turningExpression_denominator_proof (start finish : Canonical) (parameter first last : Rational) :
    (turningExpression start finish parameter first last).denominator =
      Basic.add
        (Basic.pow (Basic.linear (start.re + first * (finish.re - start.re))
          ((last - first) * (finish.re - start.re))) 2)
        (Basic.scale parameter (Basic.pow (Basic.linear (start.im + first * (finish.im - start.im))
          ((last - first) * (finish.im - start.im))) 2)) := rfl

/-- Read the original quadratic denominator without reconstructing its actual curve or derivative bank. -/
theorem turningExpression_denominator (start finish : Canonical) (parameter first last : Rational) :
    (turningExpression start finish parameter first last).denominator =
      Basic.add
        (Basic.pow (Basic.linear (start.re + first * (finish.re - start.re))
          ((last - first) * (finish.re - start.re))) 2)
        (Basic.scale parameter (Basic.pow (Basic.linear (start.im + first * (finish.im - start.im))
          ((last - first) * (finish.im - start.im))) 2)) :=
  turningExpression_denominator_proof start finish parameter first last

/-- Restrict the original affine turning table to its actual oriented interval.

The genuine denominator exclusion is transported at the same affine time.
The interval may have either sign or zero width; no width division or new
curve preparation is needed.
-/
theorem turningExpression_restrict_eval (start finish : Canonical)
    (parameter first last time : Rational)
    (defined : Evaluation.scalarEval (first + (last - first) * time)
      (turningExpression start finish parameter 0 1).denominator ≠ 0) :
    (turningExpression start finish parameter first last).eval ⟨time, 0⟩ =
      (turningExpression start finish parameter 0 1).eval
        ⟨first + (last - first) * time, 0⟩ * ⟨last - first, 0⟩ := by
  have denominator : Evaluation.scalarEval time
      (turningExpression start finish parameter first last).denominator =
      Evaluation.scalarEval (first + (last - first) * time)
        (turningExpression start finish parameter 0 1).denominator := by
    rewrite [turningExpression_denominator, turningExpression_denominator,
      Evaluation.scalarEval_add, Evaluation.scalarEval_add,
      Evaluation.scalarEval_scale, Evaluation.scalarEval_scale,
      Evaluation.scalarEval_pow, Evaluation.scalarEval_pow,
      Evaluation.scalarEval_pow, Evaluation.scalarEval_pow,
      Evaluation.scalarEval_linear, Evaluation.scalarEval_linear,
      Evaluation.scalarEval_linear, Evaluation.scalarEval_linear]
    ring1
  have intervalDefined : Evaluation.scalarEval time
      (turningExpression start finish parameter first last).denominator ≠ 0 := by
    rewrite [denominator]
    exact defined
  rewrite [RationalPolynomial.eval_scalar _ _ intervalDefined,
    RationalPolynomial.eval_scalar _ _ defined, denominator,
    turningExpression_numerator, turningExpression_numerator,
    Evaluation.scalarEval_constant, Evaluation.scalarEval_constant]
  apply Gaussian.Basic.ext
  · rewrite [Gaussian.Basic.mul_re]
    dsimp only
    rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct,
      Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rewrite [Gaussian.Basic.mul_im]
    dsimp only
    ring1

section

variable (source : RationalCurve) (start finish : Canonical) (source_eq : source = segment start finish)
variable {first last : Rational} (prepared : Prepared source first last) (parameter : Rational)

include source_eq

/-- The actual original preparation reads the same affine segment coordinates at every original parameter. -/
private theorem prepared_position (time : Rational) :
    prepared.position parameter time =
    (⟨start.re + time * (finish.re - start.re),
      start.im + time * (finish.im - start.im)⟩ : Pair Rational parameter) := by
  dsimp only [Prepared.position]
  rewrite [source_eq, segment_point]
  rfl

/-- The original supplied quotient derivative has the same original endpoint displacement at every parameter. -/
private theorem prepared_tangent (time : Rational) : prepared.tangent parameter time =
    (⟨finish.re - start.re, finish.im - start.im⟩ : Pair Rational parameter) := by
  have actual := segment_tangent start finish (prepared.differential.cast source_eq) time
  rewrite [RationalCurve.Differential.cast_tangent] at actual
  dsimp only [Prepared.tangent]
  rewrite [actual]
  rfl

/-- The actual retained expression denominator reads the same original prepared position norm on its normalized cell. -/
theorem turningExpression_norm (expression : RationalPolynomial)
    (original : expression = turningExpression start finish parameter first last) (time : Rational) :
    Evaluation.scalarEval time expression.denominator =
      (prepared.position parameter (first + (last - first) * time)).norm := by
  rewrite [original, turningExpression_denominator, Evaluation.scalarEval_add, Evaluation.scalarEval_scale,
    Evaluation.scalarEval_pow, Evaluation.scalarEval_pow, Evaluation.scalarEval_linear, Evaluation.scalarEval_linear,
    prepared_position source start finish source_eq prepared parameter]
  dsimp only [Pair.norm]
  ring1

/-- Genuine quotient tangents derive the original expression coefficient on its true denominator domain. -/
theorem turningExpression_coefficient (expression : RationalPolynomial)
    (original : expression = turningExpression start finish parameter first last) (time : Rational)
    (defined : (prepared.position parameter (first + (last - first) * time)).norm ≠ 0) :
    expression.eval ⟨time, 0⟩ = prepared.turningCoefficient parameter time := by
  have domain : Evaluation.scalarEval time expression.denominator ≠ 0 := by
    rewrite [turningExpression_norm source start finish source_eq prepared parameter expression original time]
    exact defined
  rewrite [expression.eval_scalar time domain,
    turningExpression_norm source start finish source_eq prepared parameter expression original time]
  have numerator : Evaluation.scalarEval time expression.numerator =
      (last - first) * (start.re * finish.im - start.im * finish.re) := by
    rewrite [original, turningExpression_numerator, Evaluation.scalarEval_constant]
    rfl
  rewrite [numerator]
  dsimp only [Prepared.turningCoefficient, Geometry.Rational.Plane.Turn.Differential.eta]
  rewrite [prepared_position source start finish source_eq prepared parameter,
    prepared_tangent source start finish source_eq prepared parameter]
  apply Gaussian.Basic.ext
  · change _ / _ = (last - first) * (_ / _)
    rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

/-- Actual whole-cell norm bounds certify the same original rational expression and numerator bound. -/
theorem turningExpression_bounds (expression : RationalPolynomial)
    (original : expression = turningExpression start finish parameter first last) (lower upper : Rational)
    (positive : 0 < lower)
    (uniform : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      lower ≤ (prepared.position parameter (first + (last - first) * time)).norm ∧
        (prepared.position parameter (first + (last - first) * time)).norm ≤ upper) :
    RefinementProgram.RationalBounds expression lower upper
      (((last - first) * (start.re * finish.im - start.im * finish.re)) ^ 2) := by
  refine ⟨positive, Arithmetic.sq_nonneg_direct _, ?_⟩
  intro time startBound finishBound
  rewrite [turningExpression_norm source start finish source_eq prepared parameter expression original time]
  refine ⟨(uniform time startBound finishBound).1, (uniform time startBound finishBound).2, ?_⟩
  rewrite [original, turningExpression_numerator, Evaluation.scalarEval_constant]
  exact Basic.le_refl _

/-- The actual bound-derived original rational program admits the same supplied curve's genuine turning coefficient. -/
theorem turningExpression_admits (expression : RationalPolynomial)
    (original : expression = turningExpression start finish parameter first last) (lower upper : Rational)
    (positive : 0 < lower)
    (uniform : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      lower ≤ (prepared.position parameter (first + (last - first) * time)).norm ∧
        (prepared.position parameter (first + (last - first) * time)).norm ≤ upper) :
    (RefinementProgram.ofRational expression lower upper
      (((last - first) * (start.re * finish.im - start.im * finish.re)) ^ 2)
      (turningExpression_bounds source start finish source_eq prepared parameter expression original lower upper
        positive uniform)).Admits (prepared.turningCoefficient parameter) := by
  apply (RefinementProgram.ofRational_admits expression lower upper _
    (turningExpression_bounds source start finish source_eq prepared parameter expression original lower upper
      positive uniform)).congr
  intro time startBound finishBound
  exact turningExpression_coefficient source start finish source_eq prepared parameter expression original time
    (positive.trans_le (uniform time startBound finishBound).1).ne'

omit source_eq in
/-- A true original interval source also admits the same program on its actual unit-parameter endpoint segment.

The supplied original curve, actual endpoint caches and both genuine
preparations remain unchanged. Their real affine point and derivative
laws derive the normalized coefficient identity; no source-output or turn
comparison is a premise.
-/
theorem segment_interval_admitted (source : RationalCurve) (start finish : Canonical)
    (source_original : source = segment start finish) (first last : Rational) (initial terminal : Canonical)
    (initial_original : initial = source.point first) (terminal_original : terminal = source.point last)
    (original : Prepared source first last) (restricted : Prepared (segment initial terminal) 0 1)
    (parameter : Rational) (program : RefinementProgram)
    (admitted : program.Admits (original.turningCoefficient parameter)) :
    program.Admits (restricted.turningCoefficient parameter) :=
  admitted.congr (fun time _ _ =>
    (segment_interval_coefficient source start finish source_original first last initial terminal
      initial_original terminal_original original restricted parameter time).symm)

omit source_eq in
/-- A true original preimage-cell source admits the same program on the retained nested physical segment cell.

The original curve, endpoint caches, actual signed affine map and both
supplied genuine preparations remain inputs. Their actual derivative and
width laws derive coefficient transport. Descending and zero-width cells
need no artificial orientation or division by width.
-/
theorem segment_interval_restrict_admitted (source : RationalCurve) (start finish : Canonical)
    (source_original : source = segment start finish) (first last : Rational) (initial terminal : Canonical)
    (initial_original : initial = source.point first) (terminal_original : terminal = source.point last)
    (lower upper : Rational)
    (original : Prepared source (first + (last - first) * lower) (first + (last - first) * upper))
    (restricted : Prepared (segment initial terminal) lower upper)
    (parameter : Rational) (program : RefinementProgram)
    (admitted : program.Admits (original.turningCoefficient parameter)) :
    program.Admits (restricted.turningCoefficient parameter) :=
  admitted.congr (fun time _ _ =>
    (segment_interval_restrict_coefficient source start finish source_original first last initial terminal
      initial_original terminal_original lower upper original restricted parameter time).symm)

end

open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Genuine nonzero scalar multiplication preserves both coordinates' joint nonvanishing. -/
private theorem weighted_nonzero {parameter : Rational} (value : Pair Rational parameter)
    (factor : Rational) (factorNonzero : factor ≠ 0) (nonzero : value ≠ 0) :
    Pair.scale factor value ≠ 0 := by
  intro zero
  have restored := congrArg (Pair.scale factor⁻¹) zero
  rewrite [Pair.scale_scale, Rat.Fraction.Field.inv_mul_cancel factor factorNonzero, Pair.scale_one] at restored
  apply nonzero
  apply restored.trans
  apply Pair.ext <;> change factor⁻¹ * 0 = 0 <;> ring1

/-- Three supplied preparation indices retain the exact weighted-product angular expression. -/
private theorem weighted_product_expression_of_preparations {parameter first last : Rational}
    (sourceFirst sourceLast targetFirst targetLast : Canonical)
    (source : Prepared (segment sourceFirst sourceLast) first last)
    (initial terminal : Rational)
    (original : Prepared (segment targetFirst targetLast) 0 1)
    (weighted : Prepared (segment ⟨initial * targetFirst.re, initial * targetFirst.im⟩
      ⟨terminal * targetLast.re, terminal * targetLast.im⟩) 0 1)
    (interval : Prepared (segment ⟨initial * targetFirst.re, initial * targetFirst.im⟩
      ⟨terminal * targetLast.re, terminal * targetLast.im⟩) first last)
    (factor : Pair Rational parameter)
    (initialOriginal : (⟨sourceFirst.re, sourceFirst.im⟩ : Pair Rational parameter) =
      Pair.scale initial (factor * ⟨targetFirst.re, targetFirst.im⟩))
    (terminalOriginal : (⟨sourceLast.re, sourceLast.im⟩ : Pair Rational parameter) =
      Pair.scale terminal (factor * ⟨targetLast.re, targetLast.im⟩))
    (matrix restricted : Matrix2 Rational)
    (matrixOriginal : matrix = Parameter.endpointWeights initial terminal)
    (restrictedOriginal : restricted = Parameter.restrict matrix first last)
    (positive : 0 < parameter) (factorNonzero : factor ≠ 0) (time : Rational)
    (defined : Parameter.denominator restricted time ≠ 0)
    (nonzero : (⟨targetFirst.re + Parameter.value restricted time * (targetLast.re - targetFirst.re),
      targetFirst.im + Parameter.value restricted time * (targetLast.im - targetFirst.im)⟩ :
        Pair Rational parameter) ≠ 0) :
    source.turningCoefficient parameter time =
      (turningExpression targetFirst targetLast parameter 0 1).eval
          ⟨Parameter.value restricted time, 0⟩ *
        (⟨Parameter.derivative restricted time, 0⟩ : Canonical) := by
  let weightedFirst : Canonical := ⟨initial * targetFirst.re, initial * targetFirst.im⟩
  let weightedLast : Canonical := ⟨terminal * targetLast.re, terminal * targetLast.im⟩
  have atImage : original.position parameter (Parameter.value restricted time) ≠ 0 := by
    change (⟨((segment targetFirst targetLast).point _).re,
      ((segment targetFirst targetLast).point _).im⟩ : Pair Rational parameter) ≠ 0
    rewrite [segment_point]
    exact nonzero
  have affineDefined : Parameter.denominator matrix (first + (last - first) * time) ≠ 0 := by
    have actual := (congrArg (fun value : Matrix2 Rational => Parameter.denominator value time)
      restrictedOriginal).trans (Parameter.restrict_denominator matrix first last time)
    exact fun zero => defined (actual.trans zero)
  have atAffine : original.position parameter
      (Parameter.value matrix (first + (last - first) * time)) ≠ 0 := by
    have actual := (congrArg (fun value : Matrix2 Rational => Parameter.value value time)
      restrictedOriginal).trans (Parameter.restrict_value matrix first last time)
    exact fun zero => atImage ((congrArg (original.position parameter) actual).trans zero)
  have weightedPosition := weighted_position (parameter := parameter) targetFirst targetLast initial terminal
    original weighted matrix matrixOriginal (first + (last - first) * time) affineDefined
  have intervalNonzero : interval.position parameter (first + (last - first) * time) ≠ 0 := by
    change weighted.position parameter _ ≠ 0
    rewrite [weightedPosition]
    exact weighted_nonzero _ _ affineDefined atAffine
  have firstProduct : (⟨sourceFirst.re, sourceFirst.im⟩ : Pair Rational parameter) =
      factor * ⟨weightedFirst.re, weightedFirst.im⟩ := by
    exact initialOriginal.trans (Pair.mul_scale initial factor _).symm
  have lastProduct : (⟨sourceLast.re, sourceLast.im⟩ : Pair Rational parameter) =
      factor * ⟨weightedLast.re, weightedLast.im⟩ := by
    exact terminalOriginal.trans (Pair.mul_scale terminal factor _).symm
  have product := segment_product_coefficient weightedFirst weightedLast sourceFirst sourceLast
    interval source factor firstProduct lastProduct positive factorNonzero time intervalNonzero
  have chain := weighted_interval_coefficient targetFirst targetLast initial terminal original weighted
    matrix matrixOriginal positive first last interval restricted restrictedOriginal time defined atImage
  have originalNorm : (original.position parameter
      (0 + (1 - 0) * Parameter.value restricted time)).norm ≠ 0 := by
    have unit : (0 : Rational) + (1 - 0) * Parameter.value restricted time =
        Parameter.value restricted time := by ring1
    rewrite [unit]
    exact (Pair.norm_pos positive _ atImage).ne'
  have expression := turningExpression_coefficient (segment targetFirst targetLast) targetFirst targetLast
    rfl original parameter (turningExpression targetFirst targetLast parameter 0 1) rfl
    (Parameter.value restricted time) originalNorm
  have coefficient : original.turningCoefficient parameter (Parameter.value restricted time) =
      (turningExpression targetFirst targetLast parameter 0 1).eval ⟨Parameter.value restricted time, 0⟩ := by
    exact expression.symm
  let multiplier : Canonical := ⟨Parameter.derivative restricted time, 0⟩
  have transported : original.turningCoefficient parameter (Parameter.value restricted time) * multiplier =
      (turningExpression targetFirst targetLast parameter 0 1).eval
        ⟨Parameter.value restricted time, 0⟩ * multiplier :=
    congrArg (fun value : Canonical => value * multiplier) coefficient
  exact product.trans (chain.trans transported)

/-- Actual affine endpoint weights and a fixed quadratic product derive the retained angular-expression pullback.

The supplied source preparation keeps its original differential and signed
interval. Both endpoint identities derive the complete affine product;
the true endpoint-weight homography supplies its value and derivative.
Only genuine denominator and mapped-position exclusion are required. No
source admission, integral or scan comparison is assumed or constructed.
-/
theorem weighted_product_expression_coefficient {parameter first last : Rational}
    (sourceFirst sourceLast targetFirst targetLast : Canonical)
    (source : Prepared (segment sourceFirst sourceLast) first last)
    (initial terminal : Rational) (factor : Pair Rational parameter)
    (initialOriginal : (⟨sourceFirst.re, sourceFirst.im⟩ : Pair Rational parameter) =
      Pair.scale initial (factor * ⟨targetFirst.re, targetFirst.im⟩))
    (terminalOriginal : (⟨sourceLast.re, sourceLast.im⟩ : Pair Rational parameter) =
      Pair.scale terminal (factor * ⟨targetLast.re, targetLast.im⟩))
    (matrix restricted : Matrix2 Rational)
    (matrixOriginal : matrix = Parameter.endpointWeights initial terminal)
    (restrictedOriginal : restricted = Parameter.restrict matrix first last)
    (positive : 0 < parameter) (factorNonzero : factor ≠ 0) (time : Rational)
    (defined : Parameter.denominator restricted time ≠ 0)
    (nonzero : (⟨targetFirst.re + Parameter.value restricted time * (targetLast.re - targetFirst.re),
      targetFirst.im + Parameter.value restricted time * (targetLast.im - targetFirst.im)⟩ :
        Pair Rational parameter) ≠ 0) :
    source.turningCoefficient parameter time =
      (turningExpression targetFirst targetLast parameter 0 1).eval
          ⟨Parameter.value restricted time, 0⟩ *
        (⟨Parameter.derivative restricted time, 0⟩ : Canonical) := by
  let original : Prepared (segment targetFirst targetLast) 0 1 :=
    Prepared.ofCurve (segment targetFirst targetLast) 0 1
  let weighted : Prepared (segment ⟨initial * targetFirst.re, initial * targetFirst.im⟩
      ⟨terminal * targetLast.re, terminal * targetLast.im⟩) 0 1 :=
    Prepared.ofCurve (segment ⟨initial * targetFirst.re, initial * targetFirst.im⟩
      ⟨terminal * targetLast.re, terminal * targetLast.im⟩) 0 1
  exact weighted_product_expression_of_preparations sourceFirst sourceLast targetFirst targetLast source
    initial terminal original weighted (weighted.restrict first last) factor initialOriginal terminalOriginal
    matrix restricted matrixOriginal restrictedOriginal positive factorNonzero time defined nonzero

/-- Actual weighted endpoint tables have the genuine homography angular pullback.

Both original affine tables, the fixed quadratic factor and retained
endpoint-weight matrix remain operands. The same source denominator and
mapped target position are excluded explicitly. Proof-local preparations
only invoke the existing formal coefficient laws; no client cache or
runtime preparation is constructed.
-/
theorem turningExpression_weighted_eval {parameter : Rational}
    (sourceFirst sourceLast targetFirst targetLast : Canonical)
    (initial terminal : Rational) (factor : Pair Rational parameter)
    (initialOriginal : (⟨sourceFirst.re, sourceFirst.im⟩ : Pair Rational parameter) =
      Pair.scale initial (factor * ⟨targetFirst.re, targetFirst.im⟩))
    (terminalOriginal : (⟨sourceLast.re, sourceLast.im⟩ : Pair Rational parameter) =
      Pair.scale terminal (factor * ⟨targetLast.re, targetLast.im⟩))
    (matrix : Matrix2 Rational) (matrixOriginal : matrix = Parameter.endpointWeights initial terminal)
    (positive : 0 < parameter) (factorNonzero : factor ≠ 0) (time : Rational)
    (sourceDefined : Evaluation.scalarEval time
      (turningExpression sourceFirst sourceLast parameter 0 1).denominator ≠ 0)
    (defined : Parameter.denominator matrix time ≠ 0)
    (nonzero : (⟨targetFirst.re + Parameter.value matrix time * (targetLast.re - targetFirst.re),
      targetFirst.im + Parameter.value matrix time * (targetLast.im - targetFirst.im)⟩ :
        Pair Rational parameter) ≠ 0) :
    (turningExpression sourceFirst sourceLast parameter 0 1).eval ⟨time, 0⟩ =
      (turningExpression targetFirst targetLast parameter 0 1).eval
        ⟨Parameter.value matrix time, 0⟩ * (⟨Parameter.derivative matrix time, 0⟩ : Canonical) := by
  let prepared : Prepared (segment sourceFirst sourceLast) 0 1 :=
    Prepared.ofCurve (segment sourceFirst sourceLast) 0 1
  have domain : (prepared.position parameter (0 + (1 - 0) * time)).norm ≠ 0 := by
    have actual := turningExpression_norm (segment sourceFirst sourceLast) sourceFirst sourceLast rfl
      prepared parameter (turningExpression sourceFirst sourceLast parameter 0 1) rfl time
    exact fun zero => sourceDefined (actual.trans zero)
  have coefficient := turningExpression_coefficient (segment sourceFirst sourceLast) sourceFirst sourceLast rfl
    prepared parameter (turningExpression sourceFirst sourceLast parameter 0 1) rfl time domain
  have restricted : matrix = Parameter.restrict matrix 0 1 := by
    apply Matrix2.ext <;> dsimp only [Parameter.restrict, Matrix2.mul] <;> ring1
  exact coefficient.trans (weighted_product_expression_coefficient
    sourceFirst sourceLast targetFirst targetLast prepared initial terminal factor
    initialOriginal terminalOriginal matrix matrix matrixOriginal restricted
    positive factorNonzero time defined nonzero)

/-- The same original interval table equals the unit table on its actual supplied endpoint values.

Both endpoint witnesses refer to the original affine curve. Actual table
exclusion supplies both coefficient domains, including descending or
constant intervals. The original formal point and tangent interval laws
are used through erased proof-local witnesses only.
-/
theorem turningExpression_interval_eval (start finish : Canonical)
    (parameter first last : Rational) (initial terminal : Canonical)
    (initialOriginal : initial = (segment start finish).point first)
    (terminalOriginal : terminal = (segment start finish).point last) (time : Rational)
    (defined : Evaluation.scalarEval time
      (turningExpression start finish parameter first last).denominator ≠ 0) :
    (turningExpression start finish parameter first last).eval ⟨time, 0⟩ =
      (turningExpression initial terminal parameter 0 1).eval ⟨time, 0⟩ := by
  let original : Prepared (segment start finish) first last :=
    Prepared.ofCurve (segment start finish) first last
  let restricted : Prepared (segment initial terminal) 0 1 :=
    Prepared.ofCurve (segment initial terminal) 0 1
  have sourceNorm : (original.position parameter (first + (last - first) * time)).norm ≠ 0 := by
    have actual := turningExpression_norm (segment start finish) start finish rfl original parameter
      (turningExpression start finish parameter first last) rfl time
    exact fun zero => defined (actual.trans zero)
  have position : restricted.position parameter (0 + (1 - 0) * time) =
      original.position parameter (first + (last - first) * time) := by
    have unit : (0 : Rational) + (1 - 0) * time = time := by ring1
    dsimp only [Prepared.position]
    rewrite [unit, segment_interval_point (segment start finish) start finish rfl first last
      initial terminal initialOriginal terminalOriginal time]
    rfl
  have targetNorm : (restricted.position parameter (0 + (1 - 0) * time)).norm ≠ 0 := by
    exact fun zero => sourceNorm ((congrArg Pair.norm position).symm.trans zero)
  have before := turningExpression_coefficient (segment start finish) start finish rfl original parameter
    (turningExpression start finish parameter first last) rfl time sourceNorm
  have after := turningExpression_coefficient (segment initial terminal) initial terminal rfl restricted parameter
    (turningExpression initial terminal parameter 0 1) rfl time targetNorm
  have chain := segment_interval_coefficient (segment start finish) start finish rfl first last
    initial terminal initialOriginal terminalOriginal original restricted parameter time
  exact before.trans (chain.symm.trans after.symm)

section UnitEndpointSource

open Purelib.Data.Rat
open Fraction.Order

/-- True unit endpoints give the actual original affine chord its finite quadratic norm floor and ceiling.

The supplied preparation belongs to the SAME segment from one to the
retained endpoint. Positive norm parameter and its genuine unit norm
derive the bounds on the whole unit interval, without a source admission,
turning reading, square root or supplied norm-bound certificate.
-/
theorem unit_segment_norm_bounds {curve : RationalCurve} (endpoint : Canonical)
    (curveOriginal : curve = segment 1 endpoint) (prepared : Prepared curve 0 1)
    {parameter : Rational} (positive : 0 < parameter)
    (unit : (⟨endpoint.re, endpoint.im⟩ : Pair Rational parameter).norm = 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 + endpoint.re) / 2 ≤ (prepared.position parameter time).norm ∧
      (prepared.position parameter time).norm ≤ 1 := by
  let x := endpoint.re
  let y := endpoint.im
  let value := (1 + time * (x - 1)) ^ 2 + parameter * (time * y) ^ 2
  have normOriginal : (prepared.position parameter time).norm = value := by
    rewrite [prepared_position curve 1 endpoint curveOriginal prepared parameter time]
    dsimp only [Pair.norm]
    change (1 + time * (x - 1)) * (1 + time * (x - 1)) +
      parameter * (0 + time * (y - 0)) * (0 + time * (y - 0)) = value
    dsimp only [value]
    ring1
  change x * x + parameter * y * y = 1 at unit
  have imaginary : 0 ≤ parameter * y * y :=
    (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct y)).trans_eq (by ring1)
  have realSquare : x ^ 2 ≤ (1 : Rational) ^ 2 :=
    ((show x ^ 2 = x * x + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) imaginary)).trans_eq unit
  have realUpper := Arithmetic.nonnegative_le_of_sq_le_sq (by decide : (0 : Rational) ≤ 1) realSquare
  have gap : 0 ≤ 1 - x := Arithmetic.sub_nonneg_direct realUpper
  have factorization : 2 * value = (1 + x) + (1 - x) * (2 * time - 1) ^ 2 := by
    have identity (x y parameter time : Rational) :
        2 * ((1 + time * (x - 1)) ^ 2 + parameter * (time * y) ^ 2) =
          (1 + x) + (1 - x) * (2 * time - 1) ^ 2 +
            2 * time ^ 2 * (x * x + parameter * y * y - 1) := by ring1
    have actual := identity x y parameter time
    rewrite [unit] at actual
    exact actual.trans (by ring1)
  have ceilingOriginal : 1 - value = 2 * (1 - x) * time * (1 - time) := by
    have identity (x y parameter time : Rational) :
        1 - ((1 + time * (x - 1)) ^ 2 + parameter * (time * y) ^ 2) =
          2 * (1 - x) * time * (1 - time) - time ^ 2 * (x * x + parameter * y * y - 1) := by ring1
    have actual := identity x y parameter time
    rewrite [unit] at actual
    exact actual.trans (by ring1)
  constructor
  · apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    have increase := Arithmetic.add_le_add_direct (Basic.le_refl (1 + x))
      (Arithmetic.mul_nonneg_direct gap (Arithmetic.sq_nonneg_direct (2 * time - 1)))
    have bound : 1 + x ≤ 2 * value :=
      (show 1 + x = (1 + x) + 0 by ring1).trans_le (increase.trans_eq factorization.symm)
    exact bound.trans_eq ((congrArg (2 * ·) normOriginal.symm).trans (by ring1))
  · have nonnegative := Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) gap) lower)
      (Arithmetic.sub_nonneg_direct upper)
    have difference : 0 ≤ 1 - value := nonnegative.trans_eq ceilingOriginal.symm
    have shifted := Arithmetic.add_le_add_direct difference (Basic.le_refl value)
    have bound : value ≤ 1 := (show value = 0 + value by ring1).trans_le (shifted.trans_eq (by ring1))
    exact normOriginal.trans_le bound

/-- A retained unit chord constructs its actual rational source on the derived positive denominator floor. -/
def unitProgram {curve : RationalCurve} (endpoint : Canonical)
    (curveOriginal : curve = segment 1 endpoint) (prepared : Prepared curve 0 1)
    {parameter : Rational} (positiveParameter : 0 < parameter)
    (unit : (⟨endpoint.re, endpoint.im⟩ : Pair Rational parameter).norm = 1)
    (positive : 0 < 1 + endpoint.re) (expression : RationalPolynomial)
    (expressionOriginal : expression = turningExpression 1 endpoint parameter 0 1) :
    RefinementProgram :=
  RefinementProgram.ofRational expression ((1 + endpoint.re) / 2) 1
    (((1 - 0) * ((1 : Canonical).re * endpoint.im - (1 : Canonical).im * endpoint.re)) ^ 2)
    (turningExpression_bounds curve 1 endpoint curveOriginal prepared parameter
      expression expressionOriginal ((1 + endpoint.re) / 2) 1
      (Field.div_pos_direct positive (by decide : (0 : Rational) < 2))
      (fun time lower upper => by
        have actualTime : (0 : Rational) + (1 - 0) * time = time := by ring1
        rewrite [actualTime]
        exact unit_segment_norm_bounds endpoint curveOriginal prepared positiveParameter unit time lower upper))

/-- The unit source is the original rational programme at its derived floor and SAME retained expression.

The complete equation retains the original bound proof, numerator bound,
endpoint, preparation and formal norm witness. It describes the one actual
construction; it is not an output or geometric-source comparison.
-/
private theorem unitProgram_original_proof {curve : RationalCurve} (endpoint : Canonical)
    (curveOriginal : curve = segment 1 endpoint) (prepared : Prepared curve 0 1)
    {parameter : Rational} (positiveParameter : 0 < parameter)
    (unit : (⟨endpoint.re, endpoint.im⟩ : Pair Rational parameter).norm = 1)
    (positive : 0 < 1 + endpoint.re) (expression : RationalPolynomial)
    (expressionOriginal : expression = turningExpression 1 endpoint parameter 0 1) :
    unitProgram endpoint curveOriginal prepared positiveParameter unit positive expression expressionOriginal =
      RefinementProgram.ofRational expression ((1 + endpoint.re) / 2) 1
        (((1 - 0) * ((1 : Canonical).re * endpoint.im - (1 : Canonical).im * endpoint.re)) ^ 2)
        (turningExpression_bounds curve 1 endpoint curveOriginal prepared parameter
          expression expressionOriginal ((1 + endpoint.re) / 2) 1
          (Field.div_pos_direct positive (by decide : (0 : Rational) < 2))
          (fun time lower upper => by
            have actual : (0 : Rational) + (1 - 0) * time = time := by ring1
            rewrite [actual]
            exact unit_segment_norm_bounds endpoint curveOriginal prepared positiveParameter unit
              time lower upper)) := rfl

/-- The unit source is the original rational programme at its derived floor and SAME retained expression.

The complete equation retains the original bound proof, numerator bound,
endpoint, preparation and formal norm witness. It describes the one actual
construction; it is not an output or geometric-source comparison.
-/
theorem unitProgram_original {curve : RationalCurve} (endpoint : Canonical)
    (curveOriginal : curve = segment 1 endpoint) (prepared : Prepared curve 0 1)
    {parameter : Rational} (positiveParameter : 0 < parameter)
    (unit : (⟨endpoint.re, endpoint.im⟩ : Pair Rational parameter).norm = 1)
    (positive : 0 < 1 + endpoint.re) (expression : RationalPolynomial)
    (expressionOriginal : expression = turningExpression 1 endpoint parameter 0 1) :
    unitProgram endpoint curveOriginal prepared positiveParameter unit positive expression expressionOriginal =
      RefinementProgram.ofRational expression ((1 + endpoint.re) / 2) 1
        (((1 - 0) * ((1 : Canonical).re * endpoint.im - (1 : Canonical).im * endpoint.re)) ^ 2)
        (turningExpression_bounds curve 1 endpoint curveOriginal prepared parameter
          expression expressionOriginal ((1 + endpoint.re) / 2) 1
          (Field.div_pos_direct positive (by decide : (0 : Rational) < 2))
          (fun time lower upper => by
            have actual : (0 : Rational) + (1 - 0) * time = time := by ring1
            rewrite [actual]
            exact unit_segment_norm_bounds endpoint curveOriginal prepared positiveParameter unit time lower upper)) :=
  unitProgram_original_proof endpoint curveOriginal prepared positiveParameter unit positive
    expression expressionOriginal

/-- The genuine unit chord source admits its own retained preparation's formal turning coefficient. -/
private theorem unitProgram_admitted_proof {curve : RationalCurve} (endpoint : Canonical)
    (curveOriginal : curve = segment 1 endpoint) (prepared : Prepared curve 0 1)
    {parameter : Rational} (positiveParameter : 0 < parameter)
    (unit : (⟨endpoint.re, endpoint.im⟩ : Pair Rational parameter).norm = 1)
    (positive : 0 < 1 + endpoint.re) (expression : RationalPolynomial)
    (expressionOriginal : expression = turningExpression 1 endpoint parameter 0 1) :
    (unitProgram endpoint curveOriginal prepared positiveParameter unit positive expression expressionOriginal).Admits
      (prepared.turningCoefficient parameter) :=
  turningExpression_admits curve 1 endpoint curveOriginal prepared parameter
    expression expressionOriginal ((1 + endpoint.re) / 2) 1
    (Field.div_pos_direct positive (by decide : (0 : Rational) < 2))
    (fun time lower upper => by
      have actualTime : (0 : Rational) + (1 - 0) * time = time := by ring1
      rewrite [actualTime]
      exact unit_segment_norm_bounds endpoint curveOriginal prepared positiveParameter unit time lower upper)

/-- The genuine unit chord source admits its own retained preparation's formal turning coefficient. -/
theorem unitProgram_admitted {curve : RationalCurve} (endpoint : Canonical)
    (curveOriginal : curve = segment 1 endpoint) (prepared : Prepared curve 0 1)
    {parameter : Rational} (positiveParameter : 0 < parameter)
    (unit : (⟨endpoint.re, endpoint.im⟩ : Pair Rational parameter).norm = 1)
    (positive : 0 < 1 + endpoint.re) (expression : RationalPolynomial)
    (expressionOriginal : expression = turningExpression 1 endpoint parameter 0 1) :
    (unitProgram endpoint curveOriginal prepared positiveParameter unit positive expression expressionOriginal).Admits
      (prepared.turningCoefficient parameter) :=
  unitProgram_admitted_proof endpoint curveOriginal prepared positiveParameter unit positive
    expression expressionOriginal

end UnitEndpointSource

end Purelib.RationalFunctions.Curve.Canonical.Line
