module
import Purelib.Algebra.Ring.Multiplication
import Purelib.Data.Rat.Bounds.Square

public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Data.Function.Iterate
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Rational Newton steps for positive square-root densities

A step retains its actual rational target and previous rational estimate.
On their genuine denominator domains it is positive, has a nonnegative
square residual, and contracts both that residual and the actual coordinate
derivative defect. No rational determinant factor or completed root is
constructed.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Construct one rational Newton estimate from the same target and old estimate.

The quotient uses the old estimate as its actual divisor. Coordinate
partials may be materialized once from this expression and retained by
clients through the original derivative readbacks.
-/
@[expose] def step {arity : Nat} (target estimate : RationalFunction arity) : RationalFunction arity :=
  mul (constant (1 / 2)) (add estimate (div target estimate))

/-- The new expression is defined on the two old domains when the old estimate is nonzero. -/
theorem step_defined {arity : Nat} (environment : Fin arity → Rational)
    (target estimate : RationalFunction arity) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (nonzero : estimate.eval environment ≠ 0) :
    (step target estimate).Defined environment :=
  defined_mul _ _ _ (defined_constant _ _)
    (defined_add _ _ _ estimateDefined (defined_div _ _ _ targetDefined nonzero))

/-- The actual new quotient reads the Newton average on the original nonzero estimate domain. -/
theorem step_eval {arity : Nat} (environment : Fin arity → Rational)
    (target estimate : RationalFunction arity) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (nonzero : estimate.eval environment ≠ 0) :
    (step target estimate).eval environment = (estimate.eval environment +
      target.eval environment / estimate.eval environment) / 2 := by
  rewrite [step, eval_mul, eval_constant,
    eval_add _ _ _ estimateDefined (defined_div _ _ _ targetDefined nonzero),
    eval_div _ _ _ estimateDefined nonzero]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Positive target and estimate readings give a genuinely positive new reading. -/
theorem step_positive {arity : Nat} (environment : Fin arity → Rational)
    (target estimate : RationalFunction arity) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetPositive : 0 < target.eval environment)
    (estimatePositive : 0 < estimate.eval environment) : 0 < (step target estimate).eval environment := by
  rewrite [step_eval _ _ _ targetDefined estimateDefined estimatePositive.ne']
  exact Fraction.Order.Field.div_pos_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct estimatePositive
      (Fraction.Order.Field.div_pos_direct targetPositive estimatePositive).le) (by decide)

/-- The original coordinate derivative tables give the genuine derivative of the new rational expression. -/
theorem step_derivative (direction : Fin 2) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (nonzero : estimate.eval environment ≠ 0) :
    ((step target estimate).derivative direction).eval environment =
      ((estimate.derivative direction).eval environment +
        ((target.derivative direction).eval environment * estimate.eval environment -
          target.eval environment * (estimate.derivative direction).eval environment) /
            (estimate.eval environment * estimate.eval environment)) / 2 := by
  rewrite [step, derivative_eval_mul _ _ _ _ (defined_constant _ _)
    (defined_add _ _ _ estimateDefined (defined_div _ _ _ targetDefined nonzero)),
    derivative_eval_constant, eval_constant,
    derivative_eval_add _ _ _ _ estimateDefined (defined_div _ _ _ targetDefined nonzero),
    derivative_eval_div _ _ _ _ targetDefined estimateDefined nonzero]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The scalar Newton average has its exact squared-residual recurrence. -/
private theorem squareResidual (target estimate : Rational) (nonzero : estimate ≠ 0) :
    ((estimate + target / estimate) / 2) ^ 2 - target =
      (estimate ^ 2 - target) ^ 2 / (4 * estimate ^ 2) := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have denominator : 4 * estimate ^ 2 ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct (by decide) (by simpa only [pow_two] using square)
  apply Fraction.Field.mul_right_cancel_of_ne denominator
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominator]
  calc
    _ = (((estimate + target / estimate) / 2) * 2 * estimate) ^ 2 -
        4 * target * estimate ^ 2 := by ring1
    _ = (estimate * estimate + (target / estimate) * estimate) ^ 2 -
        4 * target * estimate ^ 2 := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)]
      ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1

/-- The actual new square residual is the square of the old residual divided by the positive old square. -/
theorem step_residual {arity : Nat} (environment : Fin arity → Rational)
    (target estimate : RationalFunction arity) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (nonzero : estimate.eval environment ≠ 0) :
    (step target estimate).eval environment ^ 2 - target.eval environment =
      (estimate.eval environment ^ 2 - target.eval environment) ^ 2 /
        (4 * estimate.eval environment ^ 2) := by
  rewrite [step_eval _ _ _ targetDefined estimateDefined nonzero]
  exact squareResidual _ _ nonzero

/-- The exact derivative defect contracts by the scalar Newton residual factor. -/
private theorem derivativeDefect (target estimate targetPartial estimatePartial : Rational)
    (targetNonzero : target ≠ 0) (estimateNonzero : estimate ≠ 0) :
    (estimatePartial + (targetPartial * estimate - target * estimatePartial) /
      (estimate * estimate)) / 2 -
        ((estimate + target / estimate) / 2) * targetPartial / (2 * target) =
      (estimate ^ 2 - target) / (2 * estimate ^ 2) *
        (estimatePartial - estimate * targetPartial / (2 * target)) := by
  have square : estimate ^ 2 ≠ 0 := by
    simpa only [pow_two] using Fraction.Field.mul_ne_zero_direct estimateNonzero estimateNonzero
  have twiceTarget : 2 * target ≠ 0 := Fraction.Field.mul_ne_zero_direct (by decide) targetNonzero
  have twiceSquare : 2 * estimate ^ 2 ≠ 0 := Fraction.Field.mul_ne_zero_direct (by decide) square
  have denominator : 4 * target * estimate ^ 2 ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct (Fraction.Field.mul_ne_zero_direct (by decide) targetNonzero) square
  apply Fraction.Field.mul_right_cancel_of_ne denominator
  calc
    _ = (((estimatePartial + (targetPartial * estimate - target * estimatePartial) /
          (estimate * estimate)) / 2) * 2) * (2 * target * estimate ^ 2) -
        ((((estimate + target / estimate) / 2) * targetPartial / (2 * target)) *
          (2 * target)) * (2 * estimate ^ 2) := by ring1
    _ = 2 * target * (estimate ^ 2 * estimatePartial +
        ((targetPartial * estimate - target * estimatePartial) /
          (estimate * estimate)) * (estimate * estimate)) -
        (((estimate + target / estimate) / 2) * 2) * estimate ^ 2 * targetPartial := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0),
        Fraction.Field.div_mul_cancel_of_ne _ _ twiceTarget]
      ring1
    _ = 2 * target * (estimate ^ 2 * estimatePartial +
        (targetPartial * estimate - target * estimatePartial)) -
        (estimate * estimate + (target / estimate) * estimate) * estimate * targetPartial := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _
        (Fraction.Field.mul_ne_zero_direct estimateNonzero estimateNonzero),
        Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)]
      ring1
    _ = (estimate ^ 2 - target) * (2 * target * estimatePartial - estimate * targetPartial) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ estimateNonzero]
      ring1
    _ = _ := by
      calc
        _ = (((estimate ^ 2 - target) / (2 * estimate ^ 2)) * (2 * estimate ^ 2)) *
            (2 * target * estimatePartial -
              ((estimate * targetPartial / (2 * target)) * (2 * target))) := by
          rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ twiceSquare,
            Fraction.Field.div_mul_cancel_of_ne _ _ twiceTarget]
          rfl
        _ = _ := by ring1

/-- The actual derivative defect obeys the Newton recurrence on the two genuine positive domains.

The defect compares the actual retained coordinate derivative with the
formal density derivative `estimate * targetPartial / (2 * target)`.
That relation is derived here, rather than supplied as an exterior or
connection identity.
-/
theorem step_derivative_defect (direction : Fin 2) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetNonzero : target.eval environment ≠ 0)
    (estimateNonzero : estimate.eval environment ≠ 0) :
    ((step target estimate).derivative direction).eval environment -
      (step target estimate).eval environment * (target.derivative direction).eval environment /
        (2 * target.eval environment) =
      (estimate.eval environment ^ 2 - target.eval environment) / (2 * estimate.eval environment ^ 2) *
        ((estimate.derivative direction).eval environment -
          estimate.eval environment * (target.derivative direction).eval environment /
            (2 * target.eval environment)) := by
  rewrite [step_derivative _ _ _ _ targetDefined estimateDefined estimateNonzero,
    step_eval _ _ _ targetDefined estimateDefined estimateNonzero]
  exact derivativeDefect _ _ _ _ targetNonzero estimateNonzero

/-- Positive target readings keep the new square above the actual target and quarter the old residual. -/
theorem step_residual_bounds {arity : Nat} (environment : Fin arity → Rational)
    (target estimate : RationalFunction arity) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetPositive : 0 < target.eval environment)
    (estimatePositive : 0 < estimate.eval environment)
    (upper : target.eval environment ≤ estimate.eval environment ^ 2) :
    0 ≤ (step target estimate).eval environment ^ 2 - target.eval environment ∧
      (step target estimate).eval environment ^ 2 - target.eval environment ≤
        (estimate.eval environment ^ 2 - target.eval environment) / 4 := by
  let residual := estimate.eval environment ^ 2 - target.eval environment
  have residualNonnegative : 0 ≤ residual := Arithmetic.sub_nonneg_direct upper
  have residualUpper : residual ≤ estimate.eval environment ^ 2 := by
    exact (Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _) targetPositive.le).trans_eq
      (by ring1)
  have squarePositive : 0 < estimate.eval environment ^ 2 := by
    exact (Arithmetic.mul_pos_direct estimatePositive estimatePositive).trans_eq (by ring1)
  have denominatorPositive := Arithmetic.mul_pos_direct (show (0 : Rational) < 4 by decide) squarePositive
  rewrite [step_residual _ _ _ targetDefined estimateDefined estimatePositive.ne']
  refine ⟨Fraction.Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) denominatorPositive.le, ?_⟩
  apply (Fraction.Order.Field.div_le_iff_pos denominatorPositive).mpr
  calc
    residual ^ 2 = residual * residual := by ring1
    _ ≤ residual * estimate.eval environment ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct residualUpper residualNonnegative
    _ = (residual / 4) * (4 * estimate.eval environment ^ 2) := by
      have cancel := Fraction.Field.div_mul_cancel_of_ne residual 4 (by decide)
      calc
        _ = ((residual / 4) * 4) * estimate.eval environment ^ 2 := by rewrite [cancel]; rfl
        _ = _ := by ring1

/-- The genuine Newton residual factor lies between zero and one half. -/
private theorem factorBounds (target estimate : Rational) (targetPositive : 0 < target)
    (estimatePositive : 0 < estimate) (upper : target ≤ estimate ^ 2) :
    0 ≤ (estimate ^ 2 - target) / (2 * estimate ^ 2) ∧
      (estimate ^ 2 - target) / (2 * estimate ^ 2) ≤ 1 / 2 := by
  have squarePositive : 0 < estimate ^ 2 :=
    (Arithmetic.mul_pos_direct estimatePositive estimatePositive).trans_eq (by ring1)
  have positive := Arithmetic.mul_pos_direct (show (0 : Rational) < 2 by decide) squarePositive
  constructor
  · exact Fraction.Order.Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct upper) positive.le
  · apply (Fraction.Order.Field.div_le_iff_pos positive).mpr
    calc
      estimate ^ 2 - target ≤ estimate ^ 2 :=
        (Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _) targetPositive.le).trans_eq (by ring1)
      _ = ((1 / 2 : Rational) * 2) * estimate ^ 2 := by rewrite [show (1 / 2 : Rational) * 2 = 1 by decide]; ring1
      _ = _ := by ring1

/-- The squared actual derivative defect is at most one quarter of its old value. -/
theorem step_derivative_defect_sq_le (direction : Fin 2) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetPositive : 0 < target.eval environment)
    (estimatePositive : 0 < estimate.eval environment)
    (upper : target.eval environment ≤ estimate.eval environment ^ 2) :
    (((step target estimate).derivative direction).eval environment -
      (step target estimate).eval environment * (target.derivative direction).eval environment /
        (2 * target.eval environment)) ^ 2 ≤
      ((estimate.derivative direction).eval environment -
        estimate.eval environment * (target.derivative direction).eval environment /
          (2 * target.eval environment)) ^ 2 / 4 := by
  let defect := (estimate.derivative direction).eval environment -
    estimate.eval environment * (target.derivative direction).eval environment / (2 * target.eval environment)
  have bounds := factorBounds _ _ targetPositive estimatePositive upper
  have square := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 2
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct square (Arithmetic.sq_nonneg_direct defect)
  rewrite [step_derivative_defect _ _ _ _ targetDefined estimateDefined targetPositive.ne' estimatePositive.ne']
  calc
    _ = ((estimate.eval environment ^ 2 - target.eval environment) /
        (2 * estimate.eval environment ^ 2)) ^ 2 * defect ^ 2 := by ring1
    _ ≤ (1 / 2 : Rational) ^ 2 * defect ^ 2 := paid
    _ = defect ^ 2 / 4 := by
      rewrite [show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Actual old residual and derivative-defect payments give genuine quarter-sized successor payments.

The old upper-square certificate concerns the same target and estimate;
positivity and both new error bounds are derived from their original
quotient and derivative tables. The statement applies uniformly to every
point of any supplied domain by specialization, without a new domain owner.
-/
theorem step_paid (direction : Fin 2) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetPositive : 0 < target.eval environment)
    (estimatePositive : 0 < estimate.eval environment)
    (upper : target.eval environment ≤ estimate.eval environment ^ 2)
    (residualBudget defectBudget : Rational)
    (residualPaid : estimate.eval environment ^ 2 - target.eval environment ≤ residualBudget)
    (defectPaid : ((estimate.derivative direction).eval environment -
      estimate.eval environment * (target.derivative direction).eval environment /
        (2 * target.eval environment)) ^ 2 ≤ defectBudget) :
    (step target estimate).Defined environment ∧ 0 < (step target estimate).eval environment ∧
      (0 ≤ (step target estimate).eval environment ^ 2 - target.eval environment ∧
        (step target estimate).eval environment ^ 2 - target.eval environment ≤ residualBudget / 4) ∧
      (((step target estimate).derivative direction).eval environment -
        (step target estimate).eval environment * (target.derivative direction).eval environment /
          (2 * target.eval environment)) ^ 2 ≤ defectBudget / 4 := by
  have residual := step_residual_bounds environment target estimate targetDefined estimateDefined
    targetPositive estimatePositive upper
  have residualPayment := Arithmetic.mul_le_mul_of_nonneg_right_direct residualPaid
    (show (0 : Rational) ≤ (4 : Rational)⁻¹ by decide)
  have defectPayment := Arithmetic.mul_le_mul_of_nonneg_right_direct defectPaid
    (show (0 : Rational) ≤ (4 : Rational)⁻¹ by decide)
  exact ⟨step_defined _ _ _ targetDefined estimateDefined estimatePositive.ne',
    step_positive _ _ _ targetDefined estimateDefined targetPositive estimatePositive,
    ⟨residual.1, residual.2.trans residualPayment⟩,
    (step_derivative_defect_sq_le direction environment target estimate targetDefined estimateDefined
      targetPositive estimatePositive upper).trans defectPayment⟩

/-- Apply a supplied finite number of Newton steps to the same saved rational estimate.

The original tail-recursive finite iterator captures the target once and
feeds each actual new expression to the following step. Callers retain the
result and materialize only the derivative tables they need afterward.
-/
@[expose] def refine (target : RationalFunction 2) (count : Nat) (estimate : RationalFunction 2) :
    RationalFunction 2 := Purelib.Data.Function.iterateMap (step target) count estimate

/-- Quartering a saved payment before a finite run is the same original allowance at the successor scale. -/
private theorem quarterSuccessor (budget : Rational) (count : Nat) :
    quarterRadius (budget / 4) count = quarterRadius budget (count + 1) := by
  have first : budget / 4 = quarterRadius budget 1 := by
    dsimp only [quarterRadius]
    rewrite [pow_one]
    rfl
  rewrite [first, ← quarterRadius_add]
  exact congrArg (quarterRadius budget) (Nat.add_comm 1 count)

/-- Every finite retained Newton run has paid square and coordinate-derivative defects.

Both payments decay by the original quarter-radius at the actual finite
count. Domains, positivity and the upper-square invariant are constructed
from the genuine initial quotient data at every step, rather than accepted
as a completed-root or exterior-identity premise.
-/
theorem refine_paid (count : Nat) (direction : Fin 2) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetPositive : 0 < target.eval environment)
    (estimatePositive : 0 < estimate.eval environment)
    (upper : target.eval environment ≤ estimate.eval environment ^ 2)
    (residualBudget defectBudget : Rational)
    (residualPaid : estimate.eval environment ^ 2 - target.eval environment ≤ residualBudget)
    (defectPaid : ((estimate.derivative direction).eval environment -
      estimate.eval environment * (target.derivative direction).eval environment /
        (2 * target.eval environment)) ^ 2 ≤ defectBudget) :
    (refine target count estimate).Defined environment ∧
      0 < (refine target count estimate).eval environment ∧
      (0 ≤ (refine target count estimate).eval environment ^ 2 - target.eval environment ∧
        (refine target count estimate).eval environment ^ 2 - target.eval environment ≤
          quarterRadius residualBudget count) ∧
      (((refine target count estimate).derivative direction).eval environment -
        (refine target count estimate).eval environment * (target.derivative direction).eval environment /
          (2 * target.eval environment)) ^ 2 ≤ quarterRadius defectBudget count := by
  induction count generalizing estimate residualBudget defectBudget with
  | zero =>
    change estimate.Defined environment ∧ 0 < estimate.eval environment ∧
      (0 ≤ estimate.eval environment ^ 2 - target.eval environment ∧
        estimate.eval environment ^ 2 - target.eval environment ≤ quarterRadius residualBudget 0) ∧
      ((estimate.derivative direction).eval environment -
        estimate.eval environment * (target.derivative direction).eval environment /
          (2 * target.eval environment)) ^ 2 ≤ quarterRadius defectBudget 0
    have radius (budget : Rational) : quarterRadius budget 0 = budget := by
      dsimp only [quarterRadius]
      rewrite [pow_zero, Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide]
      ring1
    rewrite [radius residualBudget, radius defectBudget]
    exact ⟨estimateDefined, estimatePositive, ⟨Arithmetic.sub_nonneg_direct upper, residualPaid⟩, defectPaid⟩
  | succ count ih =>
    have next := step_paid direction environment target estimate targetDefined estimateDefined targetPositive
      estimatePositive upper residualBudget defectBudget residualPaid defectPaid
    have nextUpper := Arithmetic.le_of_sub_nonneg_direct next.2.2.1.1
    have later := ih (step target estimate) next.1 next.2.1 nextUpper (residualBudget / 4) (defectBudget / 4)
      next.2.2.1.2 next.2.2.2
    rewrite [quarterSuccessor, quarterSuccessor] at later
    exact later

/-- Retain the actual Newton run's domain, positivity and square-residual rate without a derivative payment.

The genuine positive upper seed and its original square budget suffice.
The original finite paid recurrence supplies these scalar consequences;
no completed root or bound on a different selected count is used.
-/
theorem refine_residual_bounds (count : Nat) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetPositive : 0 < target.eval environment)
    (estimatePositive : 0 < estimate.eval environment)
    (upper : target.eval environment ≤ estimate.eval environment ^ 2)
    (residualBudget : Rational)
    (residualPaid : estimate.eval environment ^ 2 - target.eval environment ≤ residualBudget) :
    (refine target count estimate).Defined environment ∧
      0 < (refine target count estimate).eval environment ∧
      (0 ≤ (refine target count estimate).eval environment ^ 2 - target.eval environment ∧
        (refine target count estimate).eval environment ^ 2 - target.eval environment ≤
          quarterRadius residualBudget count) := by
  let defect := (estimate.derivative 0).eval environment - estimate.eval environment *
    (target.derivative 0).eval environment / (2 * target.eval environment)
  have actual := refine_paid count 0 environment target estimate targetDefined estimateDefined targetPositive
    estimatePositive upper residualBudget (defect ^ 2) residualPaid (Fraction.Order.Basic.le_refl _)
  exact ⟨actual.1, actual.2.1, actual.2.2.1⟩

/-- A positive lower bound and a paid scalar partial square bound the constant seed defect. -/
private theorem constantDefectBound (targetValue partialValue seed lower partialBound : Rational)
    (lowerPositive : 0 < lower) (lowerBound : lower ≤ targetValue)
    (partialPaid : partialValue ^ 2 ≤ partialBound) :
    (0 - seed * partialValue / (2 * targetValue)) ^ 2 ≤ seed ^ 2 * partialBound / (4 * lower ^ 2) := by
  have fourPositive : (0 : Rational) < 4 := by decide
  have floorPositive : 0 < 4 * lower ^ 2 :=
    Arithmetic.mul_pos_direct fourPositive (Arithmetic.pow_pos_direct lowerPositive 2)
  have denominatorBound : 4 * lower ^ 2 ≤ 4 * targetValue ^ 2 :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.pow_le_pow_direct lowerPositive.le lowerBound 2) fourPositive.le
  have partialNonnegative : 0 ≤ partialBound := (Arithmetic.sq_nonneg_direct partialValue).trans partialPaid
  have numeratorBound : seed ^ 2 * partialValue ^ 2 ≤ seed ^ 2 * partialBound :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct partialPaid (Arithmetic.sq_nonneg_direct seed)
  have signedSquare (value : Rational) : (0 - value) ^ 2 = value ^ 2 := by
    rewrite [Fraction.Arithmetic.sub_eq_add_neg_direct 0 value, Fraction.Field.zero_add (-value),
      pow_two (-value), pow_two value]
    exact Purelib.Algebra.Ring.Multiplication.neg_mul_neg value value
  have quotientSquare (numerator denominator : Rational) :
      (numerator / denominator) ^ 2 = numerator ^ 2 / denominator ^ 2 := by
    rewrite [pow_two (numerator / denominator), pow_two numerator, pow_two denominator]
    exact Fraction.Field.div_mul_div_direct numerator denominator numerator denominator
  calc
    _ = (seed * partialValue / (2 * targetValue)) ^ 2 := by
      exact signedSquare _
    _ = (seed * partialValue) ^ 2 / (2 * targetValue) ^ 2 := by
      exact quotientSquare _ _
    _ = (seed ^ 2 * partialValue ^ 2) / (4 * targetValue ^ 2) := by
      rewrite [Fraction.Field.mul_pow_direct seed partialValue 2,
        Fraction.Field.mul_pow_direct 2 targetValue 2, show (2 : Rational) ^ 2 = 4 by decide]
      rfl
    _ ≤ (seed ^ 2 * partialBound) / (4 * targetValue ^ 2) := by
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct numeratorBound
        (Fraction.Order.Field.inv_pos_direct (floorPositive.trans_le denominatorBound)).le
    _ ≤ _ := by
      exact Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct seed) partialNonnegative)
        floorPositive denominatorBound

/-- Genuine target floor and partial bounds pay the constant seed's actual derivative defect. -/
theorem constant_defect_sq_le (direction : Fin 2) (environment : Fin 2 → Rational)
    (target : RationalFunction 2) (seed lower partialBound : Rational)
    (lowerPositive : 0 < lower) (lowerBound : lower ≤ target.eval environment)
    (partialPaid : (target.derivative direction).eval environment ^ 2 ≤ partialBound) :
    (((constant seed : RationalFunction 2).derivative direction).eval environment -
      (constant seed : RationalFunction 2).eval environment * (target.derivative direction).eval environment /
        (2 * target.eval environment)) ^ 2 ≤ seed ^ 2 * partialBound / (4 * lower ^ 2) := by
  rewrite [derivative_eval_constant direction environment seed, eval_constant environment seed]
  exact constantDefectBound (target.eval environment) ((target.derivative direction).eval environment)
    seed lower partialBound lowerPositive lowerBound partialPaid

/-- Every finite Newton estimate keeps the genuine target and initial positive domains.

Only the original two denominator domains and positive rational readings
are required. No upper-square invariant, residual payment or completed
square root is assumed.
-/
theorem refine_defined_positive (count : Nat) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (targetPositive : 0 < target.eval environment)
    (estimatePositive : 0 < estimate.eval environment) :
    (refine target count estimate).Defined environment ∧
      0 < (refine target count estimate).eval environment := by
  induction count generalizing estimate with
  | zero => exact ⟨estimateDefined, estimatePositive⟩
  | succ count ih =>
    exact ih (step target estimate)
      (step_defined environment target estimate targetDefined estimateDefined estimatePositive.ne')
      (step_positive environment target estimate targetDefined estimateDefined targetPositive estimatePositive)

/-- Multiplying both square target and estimate by compatible factors preserves the scalar Newton average. -/
private theorem average_scaled (target estimate scale : Rational) (nonzero : scale ≠ 0) :
    (scale * estimate + scale ^ 2 * target / (scale * estimate)) / 2 =
      scale * ((estimate + target / estimate) / 2) := by
  have quotient : scale ^ 2 * target / (scale * estimate) = scale * (target / estimate) := by
    calc
      _ = (scale * (scale * target)) / (scale * estimate) :=
        congrArg (fun value : Rational => value / (scale * estimate)) (by ring1)
      _ = (scale * target) / estimate := Fraction.Field.mul_div_mul_left_direct scale _ _ nonzero
      _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
  rewrite [quotient]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Compatible positive target and seed readings transport every original finite Newton estimate exactly.

The two rational targets and two seeds retain their own expression and
denominator owners at their supplied environments. Only the actual square
scaling of the targets and linear scaling of the initial seeds are used;
no relation between the later estimates is assumed.
-/
theorem refine_scaled_eval (count : Nat) (firstEnvironment lastEnvironment : Fin 2 → Rational)
    (firstTarget lastTarget firstEstimate lastEstimate : RationalFunction 2) (scale : Rational)
    (firstTargetDefined : firstTarget.Defined firstEnvironment)
    (lastTargetDefined : lastTarget.Defined lastEnvironment)
    (firstEstimateDefined : firstEstimate.Defined firstEnvironment)
    (lastEstimateDefined : lastEstimate.Defined lastEnvironment)
    (scalePositive : 0 < scale) (targetPositive : 0 < lastTarget.eval lastEnvironment)
    (estimatePositive : 0 < lastEstimate.eval lastEnvironment)
    (targetOriginal : firstTarget.eval firstEnvironment = scale ^ 2 * lastTarget.eval lastEnvironment)
    (estimateOriginal : firstEstimate.eval firstEnvironment = scale * lastEstimate.eval lastEnvironment) :
    (refine firstTarget count firstEstimate).eval firstEnvironment =
      scale * (refine lastTarget count lastEstimate).eval lastEnvironment := by
  induction count generalizing firstEstimate lastEstimate with
  | zero => exact estimateOriginal
  | succ count ih =>
    have firstPositive : 0 < firstEstimate.eval firstEnvironment := by
      rewrite [estimateOriginal]
      exact Fraction.Order.Arithmetic.mul_pos_direct scalePositive estimatePositive
    have nextOriginal : (step firstTarget firstEstimate).eval firstEnvironment =
        scale * (step lastTarget lastEstimate).eval lastEnvironment := by
      rewrite [step_eval _ _ _ firstTargetDefined firstEstimateDefined firstPositive.ne',
        step_eval _ _ _ lastTargetDefined lastEstimateDefined estimatePositive.ne',
        targetOriginal, estimateOriginal]
      exact average_scaled _ _ _ scalePositive.ne'
    exact ih (step firstTarget firstEstimate) (step lastTarget lastEstimate)
      (step_defined _ _ _ firstTargetDefined firstEstimateDefined firstPositive.ne')
      (step_defined _ _ _ lastTargetDefined lastEstimateDefined estimatePositive.ne')
      (step_positive _ _ _ lastTargetDefined lastEstimateDefined targetPositive estimatePositive) nextOriginal

/-- A weighted pair of actual Newton partials is the Newton partial of the weighted old jets. -/
private theorem derivative_average_linear (target estimate firstTarget lastTarget firstEstimate lastEstimate
    horizontal vertical : Rational) :
    horizontal * ((firstEstimate + (firstTarget * estimate - target * firstEstimate) /
      (estimate * estimate)) / 2) +
        vertical * ((lastEstimate + (lastTarget * estimate - target * lastEstimate) /
          (estimate * estimate)) / 2) =
      ((horizontal * firstEstimate + vertical * lastEstimate) +
        ((horizontal * firstTarget + vertical * lastTarget) * estimate -
          target * (horizontal * firstEstimate + vertical * lastEstimate)) / (estimate * estimate)) / 2 := by
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Compatible square-target and seed first jets preserve their scalar scaling under one Newton step. -/
private theorem derivative_average_scaled (target estimate targetDerivative estimateDerivative scale scaleDerivative :
    Rational) (scaleNonzero : scale ≠ 0) (estimateNonzero : estimate ≠ 0) :
    ((scaleDerivative * estimate + scale * estimateDerivative) +
      ((2 * scale * scaleDerivative * target + scale ^ 2 * targetDerivative) * (scale * estimate) -
        scale ^ 2 * target * (scaleDerivative * estimate + scale * estimateDerivative)) /
          ((scale * estimate) * (scale * estimate))) / 2 =
      scaleDerivative * ((estimate + target / estimate) / 2) +
        scale * ((estimateDerivative +
          (targetDerivative * estimate - target * estimateDerivative) / (estimate * estimate)) / 2) := by
  have scaledNonzero := Fraction.Field.mul_ne_zero_direct scaleNonzero estimateNonzero
  have squareNonzero := Fraction.Field.mul_ne_zero_direct estimateNonzero estimateNonzero
  have quotient :
      ((2 * scale * scaleDerivative * target + scale ^ 2 * targetDerivative) * (scale * estimate) -
        scale ^ 2 * target * (scaleDerivative * estimate + scale * estimateDerivative)) /
          ((scale * estimate) * (scale * estimate)) =
      scaleDerivative * (target / estimate) +
        scale * ((targetDerivative * estimate - target * estimateDerivative) / (estimate * estimate)) := by
    calc
      _ = (scaleDerivative * target * estimate +
          scale * (targetDerivative * estimate - target * estimateDerivative)) / (estimate * estimate) :=
        Fraction.Field.div_eq_div_of_cross_mul
          (Fraction.Field.mul_ne_zero_direct scaledNonzero scaledNonzero) squareNonzero (by ring1)
      _ = _ := by
        apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
        calc
          _ = scaleDerivative * target * estimate +
              scale * (targetDerivative * estimate - target * estimateDerivative) :=
            Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero
          _ = scaleDerivative * ((target / estimate) * estimate) * estimate +
              scale * (((targetDerivative * estimate - target * estimateDerivative) /
                (estimate * estimate)) * (estimate * estimate)) := by
            rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ estimateNonzero,
              Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero]
            ring1
          _ = _ := by ring1
  rewrite [quotient]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Compatible initial first jets transport every finite Newton density derivative through the original recurrence.

The two targets and two seeds retain their actual denominator and partial
owners. The scale, its actual directional variation and the two coordinate
weights describe the supplied raw initial jet equations. Later density
values and derivatives are derived, not supplied as a transport premise.
-/
theorem refine_scaled_derivative_eval (count : Nat) (direction : Fin 2)
    (firstEnvironment lastEnvironment : Fin 2 → Rational)
    (firstTarget lastTarget firstEstimate lastEstimate : RationalFunction 2)
    (scale scaleDerivative horizontal vertical : Rational)
    (firstTargetDefined : firstTarget.Defined firstEnvironment)
    (lastTargetDefined : lastTarget.Defined lastEnvironment)
    (firstEstimateDefined : firstEstimate.Defined firstEnvironment)
    (lastEstimateDefined : lastEstimate.Defined lastEnvironment)
    (scalePositive : 0 < scale) (targetPositive : 0 < lastTarget.eval lastEnvironment)
    (estimatePositive : 0 < lastEstimate.eval lastEnvironment)
    (targetOriginal : firstTarget.eval firstEnvironment = scale ^ 2 * lastTarget.eval lastEnvironment)
    (estimateOriginal : firstEstimate.eval firstEnvironment = scale * lastEstimate.eval lastEnvironment)
    (targetDerivativeOriginal : (firstTarget.derivative direction).eval firstEnvironment =
      2 * scale * scaleDerivative * lastTarget.eval lastEnvironment + scale ^ 2 *
        (horizontal * (lastTarget.derivative 0).eval lastEnvironment +
          vertical * (lastTarget.derivative 1).eval lastEnvironment))
    (estimateDerivativeOriginal : (firstEstimate.derivative direction).eval firstEnvironment =
      scaleDerivative * lastEstimate.eval lastEnvironment + scale *
        (horizontal * (lastEstimate.derivative 0).eval lastEnvironment +
          vertical * (lastEstimate.derivative 1).eval lastEnvironment)) :
    ((refine firstTarget count firstEstimate).derivative direction).eval firstEnvironment =
      scaleDerivative * (refine lastTarget count lastEstimate).eval lastEnvironment + scale *
        (horizontal * ((refine lastTarget count lastEstimate).derivative 0).eval lastEnvironment +
          vertical * ((refine lastTarget count lastEstimate).derivative 1).eval lastEnvironment) := by
  induction count generalizing firstEstimate lastEstimate with
  | zero => exact estimateDerivativeOriginal
  | succ count ih =>
    have firstPositive : 0 < firstEstimate.eval firstEnvironment := by
      rewrite [estimateOriginal]
      exact Arithmetic.mul_pos_direct scalePositive estimatePositive
    have nextOriginal := refine_scaled_eval 1 firstEnvironment lastEnvironment firstTarget lastTarget
      firstEstimate lastEstimate scale firstTargetDefined lastTargetDefined firstEstimateDefined lastEstimateDefined
      scalePositive targetPositive estimatePositive targetOriginal estimateOriginal
    change (step firstTarget firstEstimate).eval firstEnvironment =
      scale * (step lastTarget lastEstimate).eval lastEnvironment at nextOriginal
    have nextDerivativeOriginal : ((step firstTarget firstEstimate).derivative direction).eval firstEnvironment =
        scaleDerivative * (step lastTarget lastEstimate).eval lastEnvironment + scale *
          (horizontal * ((step lastTarget lastEstimate).derivative 0).eval lastEnvironment +
            vertical * ((step lastTarget lastEstimate).derivative 1).eval lastEnvironment) := by
      rewrite [step_derivative _ _ _ _ firstTargetDefined firstEstimateDefined firstPositive.ne',
        step_eval _ _ _ lastTargetDefined lastEstimateDefined estimatePositive.ne',
        step_derivative _ _ _ _ lastTargetDefined lastEstimateDefined estimatePositive.ne',
        step_derivative _ _ _ _ lastTargetDefined lastEstimateDefined estimatePositive.ne',
        targetOriginal, estimateOriginal, targetDerivativeOriginal, estimateDerivativeOriginal,
        derivative_average_linear]
      exact derivative_average_scaled _ _ _ _ _ _ scalePositive.ne' estimatePositive.ne'
    exact ih (step firstTarget firstEstimate) (step lastTarget lastEstimate)
      (step_defined _ _ _ firstTargetDefined firstEstimateDefined firstPositive.ne')
      (step_defined _ _ _ lastTargetDefined lastEstimateDefined estimatePositive.ne')
      (step_positive _ _ _ lastTargetDefined lastEstimateDefined targetPositive estimatePositive)
      nextOriginal nextDerivativeOriginal

end Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)

/-- Two retained rational factors at least one have a product at least one. -/
private theorem product_lower {first last : Rational} (before : 1 ≤ first) (after : 1 ≤ last) :
    1 ≤ first * last :=
  (show (1 : Rational) = 1 * 1 by decide).trans_le
    (Arithmetic.mul_le_mul_direct before after (by decide) ((by decide : (0 : Rational) ≤ 1).trans before))

/-- A positive lower value bound and squared denominator floor pass through the literal Newton step.

The common value floor is at most one and bounds both the target and estimate.
The conclusion uses the original denominator factors, without a sign premise.
-/
theorem step_squared_floor (environment : Fin 2 → Rational) (target estimate : RationalFunction 2)
    (lower targetFloor estimateFloor : Rational) (lowerPositive : 0 < lower)
    (lowerUnit : lower ≤ 1) (targetLower : lower ≤ target.eval environment)
    (estimateLower : lower ≤ estimate.eval environment)
    (targetFloorPositive : 0 < targetFloor) (targetDenominator : targetFloor ≤ target.denominator.eval environment ^ 2)
    (estimateFloorPositive : 0 < estimateFloor)
    (estimateDenominator : estimateFloor ≤ estimate.denominator.eval environment ^ 2) :
    lower ≤ (step target estimate).eval environment ∧
      targetFloor * lower ^ 2 * estimateFloor ^ 2 ≤ (step target estimate).denominator.eval environment ^ 2 := by
  have targetDefined : target.Defined environment := by
    intro zero
    rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide] at targetDenominator
    exact (not_lt_of_ge targetDenominator targetFloorPositive)
  have estimateDefined : estimate.Defined environment := by
    intro zero
    rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide] at estimateDenominator
    exact (not_lt_of_ge estimateDenominator estimateFloorPositive)
  have estimatePositive := lowerPositive.trans_le estimateLower
  have lowerSquare : lower ^ 2 ≤ lower := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct lowerUnit lowerPositive.le
    calc
      lower ^ 2 = lower * lower := by ring1
      _ ≤ lower * 1 := h
      _ = lower := by ring1
  have targetSquare : lower ^ 2 ≤ target.eval environment := lowerSquare.trans targetLower
  have sumSquare : 2 * lower * estimate.eval environment ≤
      estimate.eval environment ^ 2 + target.eval environment := by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (estimate.eval environment - lower))
      (Arithmetic.sub_nonneg_direct targetSquare)).trans_eq (by ring1)
  have cleared : (estimate.eval environment + target.eval environment / estimate.eval environment) *
      estimate.eval environment = estimate.eval environment ^ 2 + target.eval environment := by
    calc
      _ = estimate.eval environment ^ 2 +
          (target.eval environment / estimate.eval environment) * estimate.eval environment := by ring1
      _ = _ := congrArg (estimate.eval environment ^ 2 + ·)
        (Fraction.Field.div_mul_cancel_of_ne _ _ estimatePositive.ne')
  constructor
  · rewrite [step_eval environment target estimate targetDefined estimateDefined estimatePositive.ne']
    apply (Field.le_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
    apply Arithmetic.le_of_mul_le_mul_right_direct _ estimatePositive
    exact (by calc
      (lower * 2) * estimate.eval environment = 2 * lower * estimate.eval environment := by ring1
      _ ≤ _ := sumSquare
      _ = _ := cleared.symm)
  · have numerator := numerator_eval estimate environment estimateDefined
    have identity : (step target estimate).denominator.eval environment ^ 2 =
        target.denominator.eval environment ^ 2 * estimate.eval environment ^ 2 *
          (estimate.denominator.eval environment ^ 2) ^ 2 := by
      change (Sparse.mul (Sparse.constant 1)
        (Sparse.mul estimate.denominator (Sparse.mul target.denominator estimate.numerator))).eval environment ^ 2 = _
      rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_mul,
        Fraction.Field.one_mul, numerator]
      ring1
    have estimateValue := Arithmetic.pow_le_pow_direct lowerPositive.le estimateLower 2
    have denominatorSquare := Arithmetic.pow_le_pow_direct estimateFloorPositive.le estimateDenominator 2
    have first := Arithmetic.mul_le_mul_direct targetDenominator estimateValue
      (Arithmetic.sq_nonneg_direct lower) (Arithmetic.sq_nonneg_direct _)
    have second := Arithmetic.mul_le_mul_direct first denominatorSquare
      (Arithmetic.pow_nonneg_direct estimateFloorPositive.le 2)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
    exact second.trans_eq identity.symm

/-- The literal denominator floor after a finite suffix of Newton steps.

Each successor pays the target's squared denominator floor and the squared
value floor, then squares the previous denominator floor. The supplied seed
floor belongs to the actual retained starting expression.
-/
@[expose] def denominatorFloor (valueFloor targetFloor : Rational) : Nat → Rational → Rational
  | 0, seedFloor => seedFloor
  | count + 1, seedFloor => denominatorFloor valueFloor targetFloor count
      (targetFloor * valueFloor ^ 2 * seedFloor ^ 2)

/-- The finite denominator floor stays positive. -/
theorem denominatorFloor_pos (count : Nat) (valueFloor targetFloor seedFloor : Rational)
    (valuePositive : 0 < valueFloor) (targetPositive : 0 < targetFloor) (seedPositive : 0 < seedFloor) :
    0 < denominatorFloor valueFloor targetFloor count seedFloor := by
  induction count generalizing seedFloor with
  | zero => exact seedPositive
  | succ count ih =>
    exact ih _ (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct targetPositive
      (Arithmetic.pow_pos_direct valuePositive 2)) (Arithmetic.pow_pos_direct seedPositive 2))

/-- Each original finite Newton suffix retains its positive value and literal squared-denominator floor.

The target and seed keep their original denominator floors while each step
updates the floor by the retained factors and common positive value bound.
-/
theorem refine_squared_floor (count : Nat) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (lower targetFloor estimateFloor : Rational)
    (lowerPositive : 0 < lower) (lowerUnit : lower ≤ 1) (targetLower : lower ≤ target.eval environment)
    (estimateLower : lower ≤ estimate.eval environment)
    (targetFloorPositive : 0 < targetFloor) (targetDenominator : targetFloor ≤ target.denominator.eval environment ^ 2)
    (estimateFloorPositive : 0 < estimateFloor)
    (estimateDenominator : estimateFloor ≤ estimate.denominator.eval environment ^ 2) :
    lower ≤ (refine target count estimate).eval environment ∧
      denominatorFloor lower targetFloor count estimateFloor ≤
        (refine target count estimate).denominator.eval environment ^ 2 := by
  induction count generalizing estimate estimateFloor with
  | zero => exact ⟨estimateLower, estimateDenominator⟩
  | succ count ih =>
    have next := step_squared_floor environment target estimate lower targetFloor estimateFloor
      lowerPositive lowerUnit targetLower estimateLower targetFloorPositive targetDenominator
      estimateFloorPositive estimateDenominator
    have nextPositive := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct targetFloorPositive
      (Arithmetic.pow_pos_direct lowerPositive 2)) (Arithmetic.pow_pos_direct estimateFloorPositive 2)
    exact ih (step target estimate) _ next.1 nextPositive next.2

/-- The stepped unit seed has exactly the original target's displayed denominator. -/
theorem step_one_denominator (environment : Fin 2 → Rational) (target : RationalFunction 2) :
    (step target (constant 1)).denominator.eval environment = target.denominator.eval environment := by
  change (Sparse.mul (Sparse.constant 1) (Sparse.mul (Sparse.constant 1)
    (Sparse.mul target.denominator (Sparse.constant 1)))).eval environment = _
  rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_constant]
  ring1

/-- The actual unit-stepped finite run has its literal positive squared-denominator floor.

The seed is already one original Newton step; count zero therefore retains
exactly the target's denominator floor. All additional steps use the original
finite iterator, with no sign assumption on either displayed denominator.
-/
theorem refine_from_one_squared_floor (count : Nat) (environment : Fin 2 → Rational)
    (target : RationalFunction 2) (lower targetFloor : Rational)
    (lowerPositive : 0 < lower) (lowerUnit : lower ≤ 1) (targetLower : lower ≤ target.eval environment)
    (targetFloorPositive : 0 < targetFloor)
    (targetDenominator : targetFloor ≤ target.denominator.eval environment ^ 2) :
    lower ≤ (refine target count (step target (constant 1))).eval environment ∧
      denominatorFloor lower targetFloor count targetFloor ≤
        (refine target count (step target (constant 1))).denominator.eval environment ^ 2 := by
  have oneDenominator : (1 : Rational) ≤
      ((constant 1 : RationalFunction 2).denominator.eval environment) ^ 2 := by
    change (1 : Rational) ≤ (Sparse.constant 1).eval environment ^ 2
    rewrite [Sparse.eval_constant]
    decide
  have oneValue : lower ≤ (constant (1 : Rational) : RationalFunction 2).eval environment := by
    rewrite [eval_constant]
    exact lowerUnit
  have first := step_squared_floor environment target (constant 1) lower targetFloor 1
    lowerPositive lowerUnit targetLower oneValue targetFloorPositive targetDenominator (by decide) oneDenominator
  have seedDenominator : targetFloor ≤ (step target (constant 1)).denominator.eval environment ^ 2 := by
    rewrite [step_one_denominator]
    exact targetDenominator
  exact refine_squared_floor count environment target (step target (constant 1)) lower targetFloor targetFloor
    lowerPositive lowerUnit targetLower first.1 targetFloorPositive targetDenominator targetFloorPositive
    seedDenominator

/-- A genuine Newton step retains value and literal denominator floors one.

The original target and old estimate have values and displayed denominator
readings at least one at the same environment. The raw arithmetic factories
then give the next denominator floor directly; the value floor follows
from the Newton average and a rational square inequality. No square root,
normalization certificate or reduced replacement quotient is chosen.
-/
theorem step_lower {arity : Nat} (environment : Fin arity → Rational) (target estimate : RationalFunction arity)
    (targetLower : 1 ≤ target.eval environment) (estimateLower : 1 ≤ estimate.eval environment)
    (targetDenominator : 1 ≤ target.denominator.eval environment)
    (estimateDenominator : 1 ≤ estimate.denominator.eval environment) :
    1 ≤ (step target estimate).eval environment ∧
      1 ≤ (step target estimate).denominator.eval environment := by
  have firstPositive := (by decide : (0 : Rational) < 1).trans_le estimateLower
  have targetDefined : target.Defined environment :=
    ((by decide : (0 : Rational) < 1).trans_le targetDenominator).ne'
  have estimateDefined : estimate.Defined environment :=
    ((by decide : (0 : Rational) < 1).trans_le estimateDenominator).ne'
  constructor
  · rewrite [step_eval environment target estimate targetDefined estimateDefined firstPositive.ne']
    have square : 2 * estimate.eval environment ≤
        estimate.eval environment * estimate.eval environment + target.eval environment := by
      apply Arithmetic.le_of_sub_nonneg_direct
      exact (show (0 : Rational) ≤ (estimate.eval environment - 1) ^ 2 + (target.eval environment - 1) from
        (show (0 : Rational) = 0 + 0 by decide).trans_le
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _)
            (Arithmetic.sub_nonneg_direct targetLower))).trans_eq (by ring1)
    have cleared : (estimate.eval environment + target.eval environment / estimate.eval environment) *
        estimate.eval environment = estimate.eval environment * estimate.eval environment +
          target.eval environment := by
      calc
        _ = estimate.eval environment * estimate.eval environment +
            (target.eval environment / estimate.eval environment) * estimate.eval environment := by ring1
        _ = _ := congrArg (estimate.eval environment * estimate.eval environment + ·)
          (Fraction.Field.div_mul_cancel_of_ne _ _ firstPositive.ne')
    exact (Field.le_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
      ((show (1 : Rational) * 2 = 2 by decide).trans_le
        (Arithmetic.le_of_mul_le_mul_right_direct (square.trans_eq cleared.symm) firstPositive))
  · have numerator := (numerator_eval estimate environment estimateDefined).trans_ge
      (product_lower estimateLower estimateDenominator)
    change (1 : Rational) ≤ (Sparse.mul (Sparse.constant 1)
      (Sparse.mul estimate.denominator (Sparse.mul target.denominator estimate.numerator))).eval environment
    rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_mul, Fraction.Field.one_mul]
    exact product_lower estimateDenominator (product_lower targetDenominator numerator)

/-- Every finite retained Newton suffix preserves the same value and displayed denominator floors one.

The assertion concerns the original finite iterator and its exact supplied
seed. It derives a uniform nonzero denominator for later restriction and
curve preparation without executing, copying or changing the saved run.
-/
theorem refine_lower (count : Nat) (environment : Fin 2 → Rational) (target estimate : RationalFunction 2)
    (targetLower : 1 ≤ target.eval environment) (estimateLower : 1 ≤ estimate.eval environment)
    (targetDenominator : 1 ≤ target.denominator.eval environment)
    (estimateDenominator : 1 ≤ estimate.denominator.eval environment) :
    1 ≤ (refine target count estimate).eval environment ∧
      1 ≤ (refine target count estimate).denominator.eval environment := by
  induction count generalizing estimate with
  | zero => exact ⟨estimateLower, estimateDenominator⟩
  | succ count retained =>
      have next := step_lower environment target estimate targetLower estimateLower
        targetDenominator estimateDenominator
      exact retained (step target estimate) next.1 next.2

end Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

end

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- One genuine Newton average is an upper-square estimate on every original nonzero estimate domain.

No old upper-square invariant is needed for this first step. The original
exact squared-residual recurrence supplies its nonnegative residual.
-/
theorem step_square_upper {arity : Nat} (environment : Fin arity → Rational)
    (target estimate : RationalFunction arity) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment) (estimateNonzero : estimate.eval environment ≠ 0) :
    target.eval environment ≤ (step target estimate).eval environment ^ 2 := by
  have squarePositive : 0 < estimate.eval environment ^ 2 := by
    exact (Arithmetic.exact_rational_sq_pos estimateNonzero).trans_eq (by ring1)
  have denominatorPositive := Arithmetic.mul_pos_direct (show (0 : Rational) < 4 by decide) squarePositive
  have residual : 0 ≤ (step target estimate).eval environment ^ 2 - target.eval environment := by
    rewrite [step_residual environment target estimate targetDefined estimateDefined estimateNonzero]
    exact Fraction.Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) denominatorPositive.le
  exact Arithmetic.le_of_sub_nonneg_direct residual

/-- Finite Newton refinement preserves the same exact unit value at an original target-unit point.

Both original quotient owners remain inputs. Every intermediate domain
and unit reading follows from the actual rational step, rather than from
a supplied completed root or an initial-value approximation.
-/
theorem refine_at_one (count : Nat) (environment : Fin 2 → Rational)
    (target estimate : RationalFunction 2) (targetDefined : target.Defined environment)
    (estimateDefined : estimate.Defined environment)
    (targetOne : target.eval environment = 1) (estimateOne : estimate.eval environment = 1) :
    (refine target count estimate).Defined environment ∧ (refine target count estimate).eval environment = 1 := by
  induction count generalizing estimate with
  | zero => exact ⟨estimateDefined, estimateOne⟩
  | succ count ih =>
    have nonzero : estimate.eval environment ≠ 0 := estimateOne ▸ (by decide : (1 : Rational) ≠ 0)
    have nextDefined := step_defined environment target estimate targetDefined estimateDefined nonzero
    have nextOne : (step target estimate).eval environment = 1 := by
      rewrite [step_eval environment target estimate targetDefined estimateDefined nonzero, targetOne, estimateOne]
      decide
    exact ih (step target estimate) nextDefined nextOne

/-- A positive bounded target pays both forms of the same unit-seed first residual. -/
private theorem unit_seed_bound (target upper : Rational) (positive : 0 < target) (bounded : target ≤ upper) :
    (1 - target) ^ 2 / 4 ≤ (upper ^ 2 + 1) / 2 ∧
      ((1 - target) / 2) ^ 2 ≤ (upper ^ 2 + 1) / 2 := by
  have square := Arithmetic.pow_le_pow_direct positive.le bounded 2
  have difference := Purelib.Data.Rat.Bounds.Square.add_sq_le_two target (-1)
  have bound : (1 - target) ^ 2 ≤ 2 * (upper ^ 2 + 1) := by
    calc
      _ = (target + -1) ^ 2 := by ring1
      _ ≤ _ := difference
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct square (by decide : (-1 : Rational) ^ 2 ≤ 1)) (by decide)
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct bound (show (0 : Rational) ≤ 1 / 4 by decide)
  have residual : (1 - target) ^ 2 / 4 ≤ (upper ^ 2 + 1) / 2 :=
    (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1 :
      (1 - target) ^ 2 / 4 = (1 - target) ^ 2 * (1 / 4)).trans_le
      (paid.trans_eq (by
        calc
          _ = (upper ^ 2 + 1) * (2 * (1 / 4)) := by ring1
          _ = (upper ^ 2 + 1) * (1 / 2) := by rewrite [show (2 : Rational) * (1 / 4) = 1 / 2 by decide]; rfl
          _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1))
  have squareDivision : ((1 - target) / 2) ^ 2 = (1 - target) ^ 2 / 4 := by
    calc
      _ = ((1 - target) / 2) * ((1 - target) / 2) := by ring1
      _ = ((1 - target) * (1 - target)) / (2 * 2) := Fraction.Field.div_mul_div_direct _ _ _ _
      _ = _ := by
        rewrite [show (2 : Rational) * 2 = 4 by decide]
        exact congrArg (fun value : Rational => value / 4) (by ring1)
  exact ⟨residual, squareDivision.trans_le residual⟩

/-- A finite refinement retains its actual domain, positivity and both original paid scalar defects. -/
abbrev RefinementBounds (count : Nat) (direction : Fin 2) (environment : Fin 2 → Rational)
    (target normalizer : RationalFunction 2) (residualBudget defectBudget : Rational) : Prop :=
  normalizer.Defined environment ∧ 0 < normalizer.eval environment ∧
    (0 ≤ normalizer.eval environment ^ 2 - target.eval environment ∧
      normalizer.eval environment ^ 2 - target.eval environment ≤ quarterRadius residualBudget count) ∧
    ((normalizer.derivative direction).eval environment -
      normalizer.eval environment * (target.derivative direction).eval environment /
        (2 * target.eval environment)) ^ 2 ≤ quarterRadius defectBudget count

/-- Genuine target floor, ceiling and partial bounds pay every finite unit-seeded Newton refinement.

The first original Newton step from one constructs a positive upper-square
seed even when the target exceeds one. Both its square and derivative
payments come from the actual target bounds. The original finite refinement
then quarters those payments without a supplied root or residual premise.
-/
theorem refine_from_one_paid (count : Nat) (direction : Fin 2) (environment : Fin 2 → Rational)
    (target normalizer : RationalFunction 2)
    (original : normalizer = refine target count (step target (constant 1)))
    (targetDefined : target.Defined environment)
    (lower upper partialBound : Rational) (lowerPositive : 0 < lower)
    (lowerBound : lower ≤ target.eval environment) (upperBound : target.eval environment ≤ upper)
    (partialPaid : (target.derivative direction).eval environment ^ 2 ≤ partialBound) :
    RefinementBounds count direction environment target normalizer ((upper ^ 2 + 1) / 2)
      (((upper ^ 2 + 1) / 2) * (partialBound / (4 * lower ^ 2))) := by
  cases original
  have positive := lowerPositive.trans_le lowerBound
  have oneDefined : (constant (1 : Rational) : RationalFunction 2).Defined environment := defined_constant _ _
  have oneValue : (constant (1 : Rational) : RationalFunction 2).eval environment = 1 := eval_constant _ _
  have oneNonzero : (constant (1 : Rational) : RationalFunction 2).eval environment ≠ 0 :=
    by rewrite [oneValue]; decide
  have seedDefined := step_defined environment target (constant 1) targetDefined oneDefined oneNonzero
  have seedPositive := step_positive environment target (constant 1) targetDefined oneDefined positive
    (by rewrite [oneValue]; decide)
  have seedUpper := step_square_upper environment target (constant 1) targetDefined oneDefined oneNonzero
  have scalar := unit_seed_bound (target.eval environment) upper positive upperBound
  have seedResidual : (step target (constant 1)).eval environment ^ 2 - target.eval environment ≤
      (upper ^ 2 + 1) / 2 := by
    have exactResidual := step_residual environment target (constant 1) targetDefined oneDefined oneNonzero
    rewrite [oneValue] at exactResidual
    rewrite [show (1 : Rational) ^ 2 = 1 by decide, show (4 : Rational) * 1 = 4 by decide] at exactResidual
    exact exactResidual.trans_le scalar.1
  have constantPaid := constant_defect_sq_le direction environment target 1 lower partialBound
    lowerPositive lowerBound partialPaid
  have constantBound :
      (((constant (1 : Rational) : RationalFunction 2).derivative direction).eval environment -
        (constant (1 : Rational) : RationalFunction 2).eval environment *
          (target.derivative direction).eval environment / (2 * target.eval environment)) ^ 2 ≤
        partialBound / (4 * lower ^ 2) := constantPaid.trans_eq (by
          rewrite [show (1 : Rational) ^ 2 = 1 by decide, Fraction.Field.one_mul]
          rfl)
  have relation := step_derivative_defect direction environment target (constant 1)
    targetDefined oneDefined positive.ne' oneNonzero
  have seedDefect :
      (((step target (constant 1)).derivative direction).eval environment -
        (step target (constant 1)).eval environment * (target.derivative direction).eval environment /
          (2 * target.eval environment)) ^ 2 ≤
        ((upper ^ 2 + 1) / 2) * (partialBound / (4 * lower ^ 2)) := by
    rewrite [relation, oneValue, show (1 : Rational) ^ 2 = 1 by decide,
      show (2 : Rational) * 1 = 2 by decide, Fraction.Field.one_mul]
    calc
      _ = ((1 - target.eval environment) / 2) ^ 2 *
          ((((constant (1 : Rational) : RationalFunction 2).derivative direction).eval environment -
            (target.derivative direction).eval environment / (2 * target.eval environment)) ^ 2) := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_direct scalar.2
        (by simpa only [oneValue, Fraction.Field.one_mul] using constantBound)
        (Arithmetic.sq_nonneg_direct _)
        ((Arithmetic.sq_nonneg_direct _).trans scalar.2)
  exact refine_paid count direction environment target (step target (constant 1)) targetDefined seedDefined
    positive seedPositive seedUpper ((upper ^ 2 + 1) / 2)
    (((upper ^ 2 + 1) / 2) * (partialBound / (4 * lower ^ 2))) seedResidual seedDefect

end Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

end
