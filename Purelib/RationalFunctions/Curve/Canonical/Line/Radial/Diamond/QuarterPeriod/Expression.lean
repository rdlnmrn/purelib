module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Rational expressions of the actual finite quarter-period observation -/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Data.Rat
open Purelib.Data.List.Rat.Linear
open Fraction (Rational)
open Fraction.Order
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction (add constant coordinate inv mul)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Guarded Source)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The symbolic denominator on the same original quadrature tag. -/
private def tagNorm (parameter : RationalFunction 2) (time : Rational) : RationalFunction 2 :=
  add (constant ((1 - time) ^ 2)) (mul (constant (time ^ 2)) parameter)

/-- The symbolic norm retains the actual domain of its parameter. -/
private theorem tagNorm_defined (parameter : RationalFunction 2) (time : Rational)
    (environment : Fin 2 → Rational) (defined : parameter.Defined environment) :
    (tagNorm parameter time).Defined environment := by
  unfold tagNorm
  exact RationalFunction.defined_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined)

/-- The symbolic denominator reads the same rational turning norm. -/
private theorem tagNorm_eval (parameter : RationalFunction 2) (time : Rational)
    (environment : Fin 2 → Rational) (defined : parameter.Defined environment) :
    (tagNorm parameter time).eval environment = norm (parameter.eval environment) time := by
  unfold tagNorm norm
  rw [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined),
    RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_constant]
  ring1

/-- The actual derivative of the retained denominator is the tagged parameter derivative. -/
private theorem tagNorm_derivative (parameter : RationalFunction 2) (time : Rational)
    (environment : Fin 2 → Rational) (defined : parameter.Defined environment) (direction : Fin 2) :
    ((tagNorm parameter time).derivative direction).eval environment =
      time ^ 2 * (parameter.derivative direction).eval environment := by
  unfold tagNorm
  rw [RationalFunction.derivative_eval_add _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined),
    RationalFunction.derivative_eval_mul _ _ _ _ (RationalFunction.defined_constant _ _) defined,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant]
  ring1

/-- Materialize exactly the weighted density of one retained quadrature cell. -/
private def densityTerm (parameter : RationalFunction 2) (cell : Cell) : RationalFunction 2 :=
  mul (constant cell.signedLength) (mul parameter (inv (tagNorm parameter cell.start)))

/-- The retained expression of every actual original cell contribution. -/
private def densityTerms (parameter : RationalFunction 2) : List Cell → RationalFunction 2
  | [] => constant 0
  | first :: remaining => add (densityTerm parameter first) (densityTerms parameter remaining)

/-- A finite tagged density sum retains both its actual value and its parameter derivative.

The statement uses the same list for the symbolic realization and the
scalar quadratures. Each cell term uses the displayed norm on the actual
domain of the input parameter.
-/
private theorem densityTerms_readings (parameter : RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : parameter.Defined environment) (positive : 0 < parameter.eval environment)
    (direction : Fin 2) (cells : List Cell) :
    (densityTerms parameter cells).Defined environment ∧
      (densityTerms parameter cells).eval environment =
        Cell.taggedReading cells (densityKernel (parameter.eval environment)) ∧
      ((densityTerms parameter cells).derivative direction).eval environment =
        Cell.taggedReading cells (densityDerivative (parameter.eval environment)) *
          (parameter.derivative direction).eval environment := by
  induction cells with
  | nil =>
    exact ⟨RationalFunction.defined_constant _ _, RationalFunction.eval_constant _ _,
      (RationalFunction.derivative_eval_constant _ _ _).trans (zero_mul _).symm⟩
  | cons first remaining ih =>
    let denominator := tagNorm parameter first.start
    have denominatorDefined : denominator.Defined environment := tagNorm_defined parameter first.start _ defined
    have denominatorValue := tagNorm_eval parameter first.start environment defined
    have denominatorNonzero : denominator.eval environment ≠ 0 :=
      fun zero => (norm_pos positive first.start).ne' (denominatorValue.symm.trans zero)
    have inverseDefined := RationalFunction.defined_inv environment denominator denominatorNonzero
    have productDefined := RationalFunction.defined_mul environment parameter (inv denominator) defined inverseDefined
    have firstDefined : (densityTerm parameter first).Defined environment :=
      RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) productDefined
    refine ⟨RationalFunction.defined_add _ _ _ firstDefined ih.1, ?_, ?_⟩
    · change (add (densityTerm parameter first) (densityTerms parameter remaining)).eval environment = _
      rw [RationalFunction.eval_add _ _ _ firstDefined ih.1, ih.2.1]
      unfold densityTerm
      rw [RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_constant,
        RationalFunction.eval_inv _ _ denominatorDefined denominatorNonzero, denominatorValue]
      rfl
    · let parameterTangent := (parameter.derivative direction).eval environment
      let tailReading := Cell.taggedReading remaining (densityDerivative (parameter.eval environment))
      change ((add (densityTerm parameter first) (densityTerms parameter remaining)).derivative direction).eval
        environment = (first.signedLength * densityDerivative (parameter.eval environment) first.start +
          tailReading) * parameterTangent
      have head : ((densityTerm parameter first).derivative direction).eval environment =
          first.signedLength * densityDerivative (parameter.eval environment) first.start * parameterTangent := by
        unfold densityTerm
        rw [RationalFunction.derivative_eval_mul _ _ _ _ (RationalFunction.defined_constant _ _) productDefined,
          RationalFunction.derivative_eval_constant, RationalFunction.eval_constant,
          RationalFunction.derivative_eval_mul _ _ _ _ defined inverseDefined,
          RationalFunction.derivative_eval_inv _ _ _ denominatorDefined denominatorNonzero,
          RationalFunction.eval_inv _ _ denominatorDefined denominatorNonzero,
          tagNorm_derivative parameter first.start environment defined direction, denominatorValue]
        dsimp only [densityDerivative, parameterTangent, parameterDerivative, kernel]
        simp only [Fraction.Field.zero_mul_direct, zero_add, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.inv_mul_direct, pow_succ, pow_zero]
        ring1
      rw [RationalFunction.derivative_eval_add _ _ _ _ firstDefined ih.1, head, ih.2.2]
      change _ + tailReading * parameterTangent = _
      ring1

/-- Realize the actual positive-period quadrature as a rational expression of the supplied parameter.

The outer expression has one symbolic coordinate for the determinant.
Guarded homogeneous substitution clears its assembled quotient at a
shared degree. Pointwise readings keep the original quadrature.
-/
def densityExpression (saved : Quadrature) (parameter : RationalFunction 2) : RationalFunction 2 :=
  let coordinates (index : Fin 2) := if index = 0 then parameter else constant 0
  let source := Source.ofCoordinates coordinates
  (Guarded.ofInput (densityTerms (coordinate 0) saved.cells) source).result

/-- A symbolic tag with unit coordinate denominator has the literal norm as numerator. -/
private theorem tagNorm_coordinate_numerator (time : Rational) (environment : Fin 2 → Rational) :
    (tagNorm (coordinate 0) time).numerator.eval environment = norm (environment 0) time := by
  let input := tagNorm (coordinate 0) time
  have defined := tagNorm_defined (coordinate 0) time environment (RationalFunction.defined_ofPolynomial _ _)
  have denominator : input.denominator.eval environment = 1 := by
    dsimp only [input, tagNorm, add, mul, coordinate, constant, RationalFunction.ofPolynomial]
    rw [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_constant]
    decide +kernel
  change input.numerator.eval environment = _
  rw [input.numerator_eval environment defined, denominator, Fraction.Field.mul_one_direct]
  exact (tagNorm_eval (coordinate 0) time environment (RationalFunction.defined_ofPolynomial _ _)).trans
    (congrArg (fun value => norm value time) (RationalFunction.eval_coordinate _ _))

/-- The symbolic outer density retains the product of the original positive tag denominators. -/
private theorem densityTerms_denominator_lower (cells : List Cell) (environment : Fin 2 → Rational)
    (lower : Rational) (positive : 0 < lower) (unit : lower ≤ 1) (bounded : lower ≤ environment 0) :
    (lower / 2) ^ cells.length ≤ (densityTerms (coordinate 0) cells).denominator.eval environment := by
  have halfPositive : 0 < lower / 2 := Field.div_pos_direct positive (by decide +kernel)
  induction cells with
  | nil =>
    change (lower / 2) ^ 0 ≤ (Sparse.constant 1).eval environment
    rw [pow_zero, Sparse.eval_constant]
  | cons cell cells ih =>
    have head : (densityTerm (coordinate 0) cell).denominator.eval environment =
        norm (environment 0) cell.start := by
      change (Sparse.mul (Sparse.constant 1) (Sparse.mul (Sparse.constant 1)
        (tagNorm (coordinate 0) cell.start).numerator)).eval environment = _
      rw [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_constant,
        one_mul, one_mul, tagNorm_coordinate_numerator]
    change (lower / 2) ^ (cells.length + 1) ≤
      (Sparse.mul (densityTerm (coordinate 0) cell).denominator
        (densityTerms (coordinate 0) cells).denominator).eval environment
    rw [Sparse.eval_mul, head, pow_succ, Fraction.Field.mul_comm ((lower / 2) ^ cells.length)]
    have headBound := floor_le_norm positive.le unit bounded cell.start
    exact Arithmetic.mul_le_mul_direct headBound ih
      (Arithmetic.pow_nonneg_direct halfPositive.le cells.length) (halfPositive.le.trans headBound)

/-- Compute a positive squared denominator floor for the actual guarded density expression.

The two input floors control the original parameter value and its own
denominator. The bound uses every original tag and the same homogeneous
degree and guard used to construct the retained quotient.
-/
def densityExpressionDenominatorFloor (saved : Quadrature) (parameter : RationalFunction 2)
    (parameterFloor denominatorFloor : Rational) (parameterPositive : 0 < parameterFloor)
    (denominatorPositive : 0 < denominatorFloor) :
    {lower : Rational // 0 < lower ∧ ∀ environment : Fin 2 → Rational,
      parameterFloor ≤ parameter.eval environment → denominatorFloor ≤ parameter.denominator.eval environment ^ 2 →
        lower ≤ (saved.densityExpression parameter).denominator.eval environment ^ 2} := by
  let lower := min 1 parameterFloor
  have positive : 0 < lower := Basic.lt_min (by decide +kernel) parameterPositive
  let coordinates (index : Fin 2) := if index = 0 then parameter else constant 0
  let outer := densityTerms (coordinate 0) saved.cells
  let degree := max outer.numerator.totalDegree outer.denominator.totalDegree
  let source := Source.ofCoordinates coordinates
  let cleared := Guarded.ofInput outer source
  let outerFloor := ((lower / 2) ^ saved.cells.length) ^ 2
  have halfPositive : 0 < lower / 2 := Field.div_pos_direct positive (by decide +kernel)
  have poweredPositive := Arithmetic.pow_pos_direct halfPositive saved.cells.length
  refine ⟨outerFloor * denominatorFloor ^ (degree + 1), Arithmetic.mul_pos_direct
    (Arithmetic.pow_pos_direct poweredPositive 2) (Arithmetic.pow_pos_direct denominatorPositive _), ?_⟩
  intro environment valueBound denominatorBound
  have parameterDefined : parameter.Defined environment := by
    intro zero
    rw [zero, show (0 : Rational) ^ 2 = 0 by decide +kernel] at denominatorBound
    exact lt_irrefl _ (denominatorPositive.trans_le denominatorBound)
  have sourceDefined : source.Defined environment := ⟨parameterDefined, RationalFunction.defined_constant _ _⟩
  have sourceBound : denominatorFloor ≤ source.denominator.eval environment ^ 2 := by
    rw [source.denominator_eq]
    change _ ≤ (Sparse.mul parameter.denominator (Sparse.constant 1)).eval environment ^ 2
    rw [Sparse.eval_mul, Sparse.eval_constant, Fraction.Field.mul_one_direct]
    exact denominatorBound
  have imageBound : lower ≤ (coordinates 0).eval environment :=
    (Basic.min_le_right _ _).trans valueBound
  have outerBound := densityTerms_denominator_lower saved.cells (fun axis => (coordinates axis).eval environment)
    lower positive (Basic.min_le_left _ _) imageBound
  have paid := cleared.denominator_sq_lower environment sourceDefined denominatorFloor outerFloor
    denominatorPositive.le sourceBound (Arithmetic.pow_le_pow_direct poweredPositive.le outerBound 2)
  rw [cleared.degree_eq] at paid
  exact paid

/-- The retained expression reads the same density sum and derivative on the original positive parameter domain. -/
theorem densityExpression_readings (saved : Quadrature) (parameter : RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : parameter.Defined environment)
    (positive : 0 < parameter.eval environment) (direction : Fin 2) :
    (saved.densityExpression parameter).Defined environment ∧
      (saved.densityExpression parameter).eval environment = saved.density (parameter.eval environment) ∧
      ((saved.densityExpression parameter).derivative direction).eval environment =
        Cell.taggedReading saved.cells (densityDerivative (parameter.eval environment)) *
          (parameter.derivative direction).eval environment := by
  let coordinates (index : Fin 2) := if index = 0 then parameter else constant 0
  let outer := densityTerms (coordinate 0) saved.cells
  let image (index : Fin 2) := (coordinates index).eval environment
  have coordinateZero : coordinates 0 = parameter := rfl
  have coordinateOne : coordinates 1 = constant 0 := rfl
  let source := Source.ofCoordinates coordinates
  let cleared := Guarded.ofInput outer source
  have sourceDefined : source.Defined environment :=
    ⟨defined, RationalFunction.defined_constant _ _⟩
  have outerDomain : (coordinate (arity := 2) 0).Defined image := RationalFunction.defined_ofPolynomial _ _
  have outerValue : (coordinate (arity := 2) 0).eval image = parameter.eval environment := by
    rw [RationalFunction.eval_coordinate]
    exact congrArg (fun input : RationalFunction 2 => input.eval environment) coordinateZero
  have outerPositive : 0 < (coordinate (arity := 2) 0).eval image := outerValue.symm ▸ positive
  have first := densityTerms_readings (coordinate 0) image outerDomain outerPositive 0 saved.cells
  have last := densityTerms_readings (coordinate 0) image outerDomain outerPositive 1 saved.cells
  have domain : cleared.Domain environment := ⟨sourceDefined, first.1⟩
  change cleared.result.Defined environment ∧ cleared.result.eval environment = _ ∧
      (cleared.result.derivative direction).eval environment = _
  refine ⟨(cleared.defined_iff environment).mpr domain, ?_, ?_⟩
  · rw [cleared.eval environment domain, first.2.1, outerValue, saved.density_eq_tagged]
  · rw [cleared.derivative_eval environment domain direction, first.2.2, last.2.2,
      outerValue, coordinateZero, coordinateOne, RationalFunction.derivative_eval_constant,
      RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate]
    change Cell.taggedReading saved.cells (densityDerivative (parameter.eval environment)) *
        1 * (parameter.derivative direction).eval environment +
      Cell.taggedReading saved.cells (densityDerivative (parameter.eval environment)) * 0 * 0 = _
    ring1

/-- The finite weighted density slope reads the original parameter slope and quarter. -/
theorem densitySlope_readback (saved : Quadrature) (parameter : Rational) :
    Cell.taggedReading saved.cells (densityDerivative parameter) =
      parameter * Cell.taggedReading saved.cells (parameterDerivative parameter) + saved.read parameter := by
  rw [read, ← Cell.taggedReading_linear]
  unfold Cell.taggedReading
  apply sum_congr
  intro cell _
  unfold densityDerivative
  ring1

/-- The period-law payment controls the actual calibrated density's logarithmic derivative defect.

The original supplied scalar multiplies both the tagged density and its
differentiated reading. The actual parameter velocity scales the retained
period-law allowance, including a stationary parameter.
-/
theorem derivativeRatio_error_le (saved : Quadrature) {parameter allowance : Rational}
    (positive : 0 < parameter) (scale parameterTangent : Rational)
    (paid : Fraction.abs (2 * parameter * Cell.taggedReading saved.cells (parameterDerivative parameter) +
      saved.read parameter) ≤ allowance) :
    Fraction.abs (scale * Cell.taggedReading saved.cells (densityDerivative parameter) * parameterTangent -
      scale * saved.density parameter * (parameterTangent / (2 * parameter))) ≤
      Fraction.abs (scale * parameterTangent / 2) * allowance := by
  have twoNonzero : (2 : Rational) ≠ 0 := by decide +kernel
  have denominatorNonzero := Fraction.Field.mul_ne_zero_direct twoNonzero positive.ne'
  have half : parameter * (2 * parameter)⁻¹ = (2 : Rational)⁻¹ := by
    change parameter / (2 * parameter) = 1 / 2
    exact Fraction.Field.div_eq_div_of_cross_mul denominatorNonzero twoNonzero (by ring1)
  have correction : scale * Cell.taggedReading saved.cells (densityDerivative parameter) * parameterTangent -
      scale * saved.density parameter * (parameterTangent / (2 * parameter)) =
      (scale * parameterTangent / 2) *
        (2 * parameter * Cell.taggedReading saved.cells (parameterDerivative parameter) + saved.read parameter) := by
    rw [saved.densitySlope_readback]
    unfold density
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = scale * parameterTangent *
            (parameter * Cell.taggedReading saved.cells (parameterDerivative parameter) + saved.read parameter) -
          (scale * parameterTangent * saved.read parameter) * (parameter * (2 * parameter)⁻¹) := by ring1
      _ = _ := by
        rw [half]
        let inverse := (2 : Rational)⁻¹
        have twice : (2 : Rational) * inverse = 1 := by decide +kernel
        calc
          _ = scale * parameterTangent *
              ((2 * inverse) *
                (parameter * Cell.taggedReading saved.cells (parameterDerivative parameter) + saved.read parameter) -
                saved.read parameter * inverse) := by
            rw [twice]
            dsimp only [inverse]
            ring1
          _ = _ := by dsimp only [inverse]; ring1
  rw [correction, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct paid (Arithmetic.abs_nonneg_direct _)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
