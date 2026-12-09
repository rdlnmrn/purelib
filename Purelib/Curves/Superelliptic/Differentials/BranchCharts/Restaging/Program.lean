module

import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Restaging
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
public import Purelib.Integration.Program.Gaussian.Basic
public import Purelib.Integration.Program.Gaussian.Observation
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Derivative.Bounds
import Purelib.Tactic.Ring

/-! # Geometric variation of the exact staged branch primitive increment -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg normSq_eq_canonical)
open Rat.Fraction (Rational)
open Branches (Neighborhoods)
open Rat.Fraction.Order
open Purelib.Polynomial
open Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian (ParameterObservation)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg quarterRadius_eq_mul_pow)

set_option cleanup.letToHave false in
/-- Prepare the branch primitive path program from its exact staged models and two bounded endpoint readings.

The supplied path models have the original signed primitive increment and zero cell allowance.
The movement receipts bound both endpoint series at their independent sampled stages.
-/
public def prepareIncrementProgram
    {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {neighborhoods : Neighborhoods curve}
    {branch : Fin curve.polynomial.natDegree}
    (center : neighborhoods.Coordinate branch 0 (neighborhoods.zero_inside branch))
    (higher : 1 < curve.polynomial.natDegree) (support region : Geometry.Rational.Box)
    (modelStage : Nat → Nat) (modelFloor : ∀ index, index ≤ modelStage index)
    (models : (stage : Nat) → (model : rows.BranchPolynomial center stage) × DensePrimitive model.polynomial region)
    (origin finish : Nat → Canonical) (originInside : ∀ index, support.Contains (origin index))
    (finishInside : ∀ index, support.Contains (finish index))
    (originPaid : ParameterObservation origin) (finishPaid : ParameterObservation finish)
    (model : Nat → PathModel)
    (read : ∀ index, (model index).integralSample =
      (models (modelStage index)).2.value.eval (finish index) -
        (models (modelStage index)).2.value.eval (origin index))
    (allowance : ∀ index, (model index).aggregateAllowance = 0) :
    {program : RefinementProgram // ∀ index,
      program.model index = model index ∧ (program.model index).aggregateAllowance = 0} := by
  let originScale := originPaid.val
  let finishScale := finishPaid.val
  let scale := centerStageScale rows center higher support
  let ceiling := valueCeiling rows neighborhoods higher support
  let diameter := support.diagonalSq
  let errorScale := 2 * (4 * ceiling * (originScale + finishScale) + 2 * scale * diameter)
  let centerBound := 2 * ceiling * diameter
  have scaleNonnegative : 0 ≤ scale :=
    Curve.RowPolynomials.BranchPolynomial.centerStageScale_nonnegative rows center higher support
  have ceilingNonnegative : 0 ≤ ceiling := (normSq_nonneg _).trans
    ((models (modelStage 0)).1.value_le higher (originInside 0))
  have twiceCeiling : 0 ≤ 2 * ceiling := Arithmetic.mul_nonneg_direct (by decide) ceilingNonnegative
  have fourCeiling : 0 ≤ 4 * ceiling := Arithmetic.mul_nonneg_direct (by decide) ceilingNonnegative
  have diameterNonnegative : 0 ≤ diameter :=
    (normSq_nonneg (finish 0 - origin 0)).trans (support.normSq_sub_le_diagonalSq (finishInside 0) (originInside 0))
  have nonnegative : 0 ≤ errorScale := Arithmetic.mul_nonneg_direct (by decide)
    (add_nonneg (Arithmetic.mul_nonneg_direct fourCeiling (add_nonneg originPaid.property.1 finishPaid.property.1))
      (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) scaleNonnegative) diameterNonnegative))
  refine ⟨{
    model := model
    errorScale := errorScale
    errorScale_nonneg := nonnegative
    modelAllowance_le := fun index => (allowance index).trans_le (quarterRadius_nonneg nonnegative index)
    later_close := ?_
    centerBound := centerBound
    centerBound_nonneg := Arithmetic.mul_nonneg_direct twiceCeiling diameterNonnegative
    sample_bounded := ?_ }, ?_⟩
  · intro earlier later ordered
    let first := models (modelStage earlier)
    let last := models (modelStage later)
    have originGap := originPaid.property.2 earlier later ordered
    have finishGap := finishPaid.property.2 earlier later ordered
    have actual := first.1.primitive_increment_stage_gap_le last.1 higher (modelFloor earlier)
      (ordered.trans (modelFloor later)) first.2 last.2
      (originInside earlier) (finishInside earlier) (originInside later) (finishInside later) originGap finishGap
    have chord := support.normSq_sub_le_diagonalSq (finishInside earlier) (originInside earlier)
    have centerMove := Arithmetic.mul_le_mul_of_nonneg_left_direct chord
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
        (quarterRadius_nonneg scaleNonnegative earlier))
    have bound := actual.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) centerMove) (by decide))
    have same : 2 * (4 * ceiling * (quarterRadius originScale earlier + quarterRadius finishScale earlier) +
        2 * quarterRadius scale earlier * diameter) = quarterRadius errorScale earlier := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      unfold errorScale
      ring1
    rw [← normSq_eq_canonical, read later, read earlier]
    exact bound.trans_eq same
  · intro index
    let entry := models (modelStage index)
    let value := entry.2.value
    have estimate := Derivative.Bounds.eval_sub_eval_le_of_derivative_bound value
      (originInside index) (finishInside index) ceiling fun point contained =>
        (congrArg normSq (entry.2.derivative_eq point)).trans_le (entry.1.value_le higher contained)
    rw [← normSq_eq_canonical, read index]
    exact estimate.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (support.normSq_sub_le_diagonalSq (finishInside index) (originInside index)) twiceCeiling)
  · intro index
    exact ⟨rfl, allowance index⟩

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial
