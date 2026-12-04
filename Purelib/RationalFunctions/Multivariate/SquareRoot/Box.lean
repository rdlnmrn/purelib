module

public import Purelib.RationalFunctions.Multivariate.SquareRoot
public import Purelib.RationalFunctions.Multivariate.SquareRoot.Request
public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box.Arithmetic
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Function.Iterate
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Genuine whole-box coefficient bounds for rational Newton density steps

The original positive target floor and true upper-square invariant derive
the actual divisor numerator floors. Only the five scalar bound tables
are iterated alongside the independently retained original Newton expression;
no expression or metric is reconstructed by a bound-table reader.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Data renaming Vector → VectorData

/-- Derive one actual Newton expression's five-entry bound table from the same target and saved table. -/
@[expose] def stepData (targetData : VectorData Rational 5) (lower : Rational)
    (savedData : VectorData Rational 5) : VectorData Rational 5 :=
  Reciprocal.CoefficientBounds.mulData (Reciprocal.CoefficientBounds.constantData (1 / 2))
    (Reciprocal.CoefficientBounds.addData savedData
      (Reciprocal.CoefficientBounds.divData targetData savedData (lower * savedData.get 0)))

/-- Finite scalar-table refinement starts from the supplied saved table without replaying any expression. -/
@[expose] def refineData (targetData : VectorData Rational 5) (lower : Rational) (count : Nat)
    (savedData : VectorData Rational 5) : VectorData Rational 5 :=
  Purelib.Data.Function.iterateMap (stepData targetData lower) count savedData

variable {box : Box} {direction : Fin 2}

/-- Compute a positive coarse seed value from the same retained numerator and denominator square budgets. -/
@[expose] def seedValue (data : VectorData Rational 5) : Rational := Reciprocal.valueScale data + 1

/-- The actual constant-seed derivative allowance uses the same five raw bounds and positive target floor. -/
@[expose] def seedDefectScale (data : VectorData Rational 5) (lower : Rational) : Rational :=
  seedValue data ^ 2 * (2 * (data.get 3 * data.get 1 + data.get 2 * data.get 4) / data.get 0 ^ 2) /
    (4 * lower ^ 2)

/-- Genuine original quotient bounds give a strictly positive retained seed value. -/
theorem seedValue_positive {target : RationalFunction 2} {data : VectorData Rational 5}
    (bounds : Reciprocal.CoefficientBounds box target direction data) : 0 < seedValue data := by
  exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (Reciprocal.valueScale_nonnegative bounds)).trans_eq (by dsimp only [seedValue]; ring1)

/-- Genuine original raw coefficient bounds give a nonnegative constant-seed coordinate-defect scale. -/
theorem seedDefectScale_nonnegative {target : RationalFunction 2} {data : VectorData Rational 5}
    (bounds : Reciprocal.CoefficientBounds box target direction data) (lower : Rational) :
    0 ≤ seedDefectScale data lower := by
  have upperPositive := bounds.1.trans_le bounds.2.1
  have coordinateBound := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct bounds.2.2.2.1 upperPositive.le)
        (Arithmetic.mul_nonneg_direct bounds.2.2.1 bounds.2.2.2.2.1)))
    (Arithmetic.sq_nonneg_direct (data.get 0))
  exact Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) coordinateBound)
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (Arithmetic.sq_nonneg_direct lower))

/-- Original whole-box raw bounds derive the domain, upper-square and coordinate defect of an actual constant seed.

The supplied expression is adopted through its exact original constant
constructor equation. Its positive value and residual budget are computed
from the retained raw table; the true target floor and raw numerator and
denominator partial bounds derive the coordinate-defect budget. No desired
Newton error, derivative bound or physical integral relation is supplied.
-/
theorem seed_bounds {target : RationalFunction 2} {data : VectorData Rational 5}
    (bounds : Reciprocal.CoefficientBounds box target direction data)
    (lower : Rational) (positive : 0 < lower)
    (targetLower : ∀ point : Canonical, box.Contains point →
      lower ≤ target.eval (fun component => if component.val = 0 then point.re else point.im))
    (estimate : RationalFunction 2) (original : estimate = RationalFunction.constant (seedValue data))
    (point : Canonical) (inside : box.Contains point) :
    let environment := fun component : Fin 2 => if component.val = 0 then point.re else point.im
    target.Defined environment ∧ 0 < target.eval environment ∧
      estimate.Defined environment ∧ 0 < estimate.eval environment ∧
      target.eval environment ≤ estimate.eval environment ^ 2 ∧
      estimate.eval environment ^ 2 - target.eval environment ≤ seedValue data ^ 2 ∧
      ((estimate.derivative direction).eval environment - estimate.eval environment *
        (target.derivative direction).eval environment / (2 * target.eval environment)) ^ 2 ≤
          seedDefectScale data lower := by
  let environment := fun component : Fin 2 => if component.val = 0 then point.re else point.im
  have actual := bounds.2.2.2.2.2 point inside
  have domain := RationalFunction.defined_of_square_lower target environment _ bounds.1 actual.1
  have targetPositive := positive.trans_le (targetLower point inside)
  have nonnegative := Reciprocal.valueScale_nonnegative bounds
  have seedPositive := seedValue_positive bounds
  have seedOne : 1 ≤ seedValue data :=
    (show (1 : Rational) = 0 + 1 by decide).trans_le
      (Arithmetic.add_le_add_right_direct nonnegative 1)
  have square := RationalFunction.value_square_le target environment _ _ bounds.1 actual.1 actual.2.2.1
  have coarse : Reciprocal.valueScale data ≤ seedValue data ^ 2 := by
    have excess := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (Reciprocal.valueScale data)) nonnegative)
      (by decide : (0 : Rational) ≤ 1)
    exact Arithmetic.le_of_sub_nonneg_direct (excess.trans_eq (by dsimp only [seedValue]; ring1))
  have valueUpper := Arithmetic.le_of_sq_le_sq_direct seedPositive.le (square.trans coarse)
  have seedUpper : seedValue data ≤ seedValue data ^ 2 :=
    (show seedValue data = 1 * seedValue data by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct seedOne seedPositive.le).trans_eq (by ring1))
  have derivativeBound := RationalFunction.partial_square_le target environment direction (target.derivative direction)
    rfl _ _ _ _ _ bounds.1 actual.1 actual.2.1 actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2
  have defect := constant_defect_sq_le direction environment target (seedValue data) lower _
    positive (targetLower point inside) derivativeBound
  dsimp only
  refine ⟨domain, targetPositive, ?_, ?_, ?_, ?_, ?_⟩
  · rewrite [original]
    exact RationalFunction.defined_constant _ _
  · rewrite [original, RationalFunction.eval_constant]
    exact seedPositive
  · rewrite [original, RationalFunction.eval_constant]
    exact valueUpper.trans seedUpper
  · rewrite [original, RationalFunction.eval_constant]
    exact (Arithmetic.sub_le_sub_left_direct targetPositive.le (seedValue data ^ 2)).trans_eq (by ring1)
  · rewrite [original]
    exact defect

/-- True target floor and the actual old upper-square invariant pay every raw coefficient of the same Newton step. -/
theorem step_coefficient_bounds {target estimate : RationalFunction 2}
    {targetData estimateData : VectorData Rational 5}
    (targetBounds : Reciprocal.CoefficientBounds box target direction targetData)
    (estimateBounds : Reciprocal.CoefficientBounds box estimate direction estimateData)
    (lower : Rational) (positive : 0 < lower)
    (targetLower : ∀ point : Canonical, box.Contains point →
      lower ≤ target.eval (fun component => if component.val = 0 then point.re else point.im))
    (upper : ∀ point : Canonical, box.Contains point →
      target.eval (fun component => if component.val = 0 then point.re else point.im) ≤
        estimate.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2)
    (output : RationalFunction 2) (output_eq : output = step target estimate)
    (data : VectorData Rational 5) (data_eq : data = stepData targetData lower estimateData) :
    Reciprocal.CoefficientBounds box output direction data := by
  have numeratorFloor := Reciprocal.CoefficientBounds.numerator_square_lower estimateBounds lower
    (fun point inside => (targetLower point inside).trans (upper point inside))
  have quotient := Reciprocal.CoefficientBounds.div targetBounds estimateBounds
    (lower * estimateData.get 0) (Arithmetic.mul_pos_direct positive estimateBounds.1) numeratorFloor
    (RationalFunction.div target estimate) rfl
    (Reciprocal.CoefficientBounds.divData targetData estimateData (lower * estimateData.get 0)) rfl
  have added := Reciprocal.CoefficientBounds.add estimateBounds quotient
    (RationalFunction.add estimate (RationalFunction.div target estimate)) rfl
    (Reciprocal.CoefficientBounds.addData estimateData
      (Reciprocal.CoefficientBounds.divData targetData estimateData (lower * estimateData.get 0))) rfl
  exact Reciprocal.CoefficientBounds.mul
    (Reciprocal.CoefficientBounds.constant (box := box) (direction := direction) (1 / 2)
      (RationalFunction.constant (1 / 2)) rfl (Reciprocal.CoefficientBounds.constantData (1 / 2)) rfl)
    added output output_eq data data_eq

/-- All finite saved refinements satisfy the original whole-box coefficient contract with their actual bound tables. -/
theorem refine_coefficient_bounds (count : Nat) {target estimate : RationalFunction 2}
    {targetData estimateData : VectorData Rational 5}
    (targetBounds : Reciprocal.CoefficientBounds box target direction targetData)
    (estimateBounds : Reciprocal.CoefficientBounds box estimate direction estimateData)
    (lower : Rational) (positive : 0 < lower)
    (targetLower : ∀ point : Canonical, box.Contains point →
      lower ≤ target.eval (fun component => if component.val = 0 then point.re else point.im))
    (estimatePositive : ∀ point : Canonical, box.Contains point →
      0 < estimate.eval (fun component => if component.val = 0 then point.re else point.im))
    (upper : ∀ point : Canonical, box.Contains point →
      target.eval (fun component => if component.val = 0 then point.re else point.im) ≤
        estimate.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2) :
    Reciprocal.CoefficientBounds box (refine target count estimate) direction
      (refineData targetData lower count estimateData) := by
  induction count generalizing estimate estimateData with
  | zero => exact estimateBounds
  | succ count ih =>
    have nextBounds := step_coefficient_bounds targetBounds estimateBounds lower positive targetLower upper
      (step target estimate) rfl (stepData targetData lower estimateData) rfl
    have nextPositive (point : Canonical) (inside : box.Contains point) :=
      step_positive _ target estimate
        (defined_of_square_lower _ _ _ targetBounds.1 (targetBounds.2.2.2.2.2 point inside).1)
        (defined_of_square_lower _ _ _ estimateBounds.1 (estimateBounds.2.2.2.2.2 point inside).1)
        (positive.trans_le (targetLower point inside)) (estimatePositive point inside)
    have nextUpper (point : Canonical) (inside : box.Contains point) :=
      Arithmetic.le_of_sub_nonneg_direct
        (step_residual_bounds _ target estimate
          (defined_of_square_lower _ _ _ targetBounds.1 (targetBounds.2.2.2.2.2 point inside).1)
          (defined_of_square_lower _ _ _ estimateBounds.1 (estimateBounds.2.2.2.2.2 point inside).1)
          (positive.trans_le (targetLower point inside)) (estimatePositive point inside) (upper point inside)).1
    exact ih nextBounds nextPositive nextUpper

/-- Adopt the supplied actual refined expression and independently saved scalar table through their exact equations. -/
theorem refine_coefficient_bounds_of_eq (count : Nat) {target estimate : RationalFunction 2}
    {targetData estimateData : VectorData Rational 5}
    (targetBounds : Reciprocal.CoefficientBounds box target direction targetData)
    (estimateBounds : Reciprocal.CoefficientBounds box estimate direction estimateData)
    (lower : Rational) (positive : 0 < lower)
    (targetLower : ∀ point : Canonical, box.Contains point →
      lower ≤ target.eval (fun component => if component.val = 0 then point.re else point.im))
    (estimatePositive : ∀ point : Canonical, box.Contains point →
      0 < estimate.eval (fun component => if component.val = 0 then point.re else point.im))
    (upper : ∀ point : Canonical, box.Contains point →
      target.eval (fun component => if component.val = 0 then point.re else point.im) ≤
        estimate.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2)
    (output : RationalFunction 2) (output_eq : output = refine target count estimate)
    (data : VectorData Rational 5) (data_eq : data = refineData targetData lower count estimateData) :
    Reciprocal.CoefficientBounds box output direction data := by
  cases output_eq
  cases data_eq
  exact refine_coefficient_bounds count targetBounds estimateBounds lower positive targetLower estimatePositive upper

/-- A genuine retained seed request derives the same refined density's whole-box raw coefficient bounds.

The original request retains its actual finite Newton expression and count.
The supplied seed and scalar tables have their exact original constructor
and refinement equations. True target bounds and its positive whole-box
floor derive the initial domain, positivity and upper-square invariant;
no requested density bound, stage equality or error payment is assumed.
-/
theorem Request.seed_coefficient_bounds {target estimate : RationalFunction 2}
    {targetData : VectorData Rational 5} {scale epsilon : Rational}
    (request : Request target estimate scale epsilon)
    (targetBounds : Reciprocal.CoefficientBounds box target direction targetData)
    (lower : Rational) (positive : 0 < lower)
    (targetLower : ∀ point : Canonical, box.Contains point →
      lower ≤ target.eval (fun component => if component.val = 0 then point.re else point.im))
    (estimateOriginal : estimate = RationalFunction.constant (seedValue targetData))
    (seedData : VectorData Rational 5)
    (seedDataOriginal : seedData = Reciprocal.CoefficientBounds.constantData (seedValue targetData))
    (data : VectorData Rational 5)
    (dataOriginal : data = refineData targetData lower request.selection.stage seedData) :
    Reciprocal.CoefficientBounds box request.last direction data := by
  have seedBounds := Reciprocal.CoefficientBounds.constant (box := box) (direction := direction)
    (seedValue targetData) estimate estimateOriginal seedData seedDataOriginal
  have seed (point : Canonical) (inside : box.Contains point) :=
    seed_bounds targetBounds lower positive targetLower estimate estimateOriginal point inside
  exact refine_coefficient_bounds_of_eq request.selection.stage targetBounds seedBounds lower positive targetLower
    (fun point inside => (seed point inside).2.2.2.1)
    (fun point inside => (seed point inside).2.2.2.2.1) request.last request.last_original data dataOriginal

end Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot
