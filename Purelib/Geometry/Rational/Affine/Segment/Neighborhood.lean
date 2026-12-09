module

public import Purelib.Geometry.Rational.Affine.Segment
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Positive unit segment points in original squared-distance neighborhoods -/

namespace Purelib.Geometry.Rational.Affine.Segment

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A positive unit coefficient reaches any positive squared neighborhood of its same affine origin. -/
public theorem exists_positive_point_near_source (origin target : Canonical)
    {allowance : Fraction.Rational} (positive : 0 < allowance) :
    ∃ ratio : Fraction.Rational, (0 < ratio ∧ ratio ≤ 1) ∧
      Norm.Basic.normSq (line origin (target - origin) ratio - origin) < allowance := by
  let cost := Norm.Basic.normSq (target - origin)
  let ratio := min (1 : Fraction.Rational) (allowance / (cost + 1))
  have costNonnegative : 0 ≤ cost := Norm.Basic.normSq_nonneg _
  have denominatorPositive : 0 < cost + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct costNonnegative (by decide)
  have ratioPositive : 0 < ratio :=
    Basic.lt_min (by decide) (Field.div_pos_direct positive denominatorPositive)
  have ratioLe : ratio ≤ 1 := Basic.min_le_left _ _
  have ratioSquared : ratio ^ 2 ≤ ratio :=
    (show ratio ^ 2 = ratio * ratio by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct ratioLe ratioPositive.le).trans_eq
        (Fraction.Field.mul_one_direct ratio))
  have originRead := congrArg (fun point : Canonical =>
    Norm.Basic.normSq (line origin (target - origin) ratio - point)) (line_zero origin (target - origin))
  have distance : Norm.Basic.normSq (line origin (target - origin) ratio - origin) = cost * ratio ^ 2 :=
    originRead.symm.trans ((normSq_line_sub origin (target - origin) ratio 0).trans
      (congrArg (fun value : Fraction.Rational => cost * value ^ 2) (show ratio - 0 = ratio by ring1)))
  refine ⟨ratio, ⟨ratioPositive, ratioLe⟩, ?_⟩
  exact distance.trans_lt ((Arithmetic.mul_le_mul_of_nonneg_left_direct ratioSquared costNonnegative).trans_lt
    (Field.mul_min_one_div_lt costNonnegative positive))

open Purelib
open Purelib.Data
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- One retained search and positive clock step paying the displayed affine direction's squared displacement. -/
@[expose] public def LocalStep (direction : Canonical) (quadrance radius : Fraction.Rational) : Type :=
  (selection : Search.Selection 1 0 (radius ^ 2 / (quadrance + 1))) ×
    {value : Fraction.Rational // value = min (1 / 2) selection.allowance ∧ 0 < value ∧ value ≤ 1 / 2 ∧
      normSq direction * value ^ 2 < radius ^ 2}

/-- Compute one local clock step using the supplied actual direction quadrance and a positive physical radius.

The original selection retains its attained allowance. The step reads
that saved allowance, rather than evaluating another quarter schedule or
search. Its displacement budget remains valid for a stationary direction.
-/
public def prepareLocalStep (direction : Canonical) (quadrance radius : Fraction.Rational)
    (quadrance_eq : quadrance = normSq direction) (positive : 0 < radius) : LocalStep direction quadrance radius := by
  have nonnegative : 0 ≤ quadrance := quadrance_eq.symm ▸ Gaussian.Norm.Basic.normSq_nonneg direction
  have factorPositive : 0 < quadrance + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide)
  have targetPositive : 0 < radius ^ 2 / (quadrance + 1) :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) factorPositive
  let selection := Search.Selection.build 1 (by decide) 0 (radius ^ 2 / (quadrance + 1)) targetPositive
  have allowancePositive : 0 < selection.allowance :=
    (quarterRadius_pos (by decide : (0 : Fraction.Rational) < 1) selection.stage).trans_eq
      selection.allowance_eq.symm
  let step := min (1 / 2) selection.allowance
  have stepPositive : 0 < step := Basic.lt_min (by decide) allowancePositive
  have halfBound : step ≤ 1 / 2 := Basic.min_le_left _ _
  have unitBound : step ≤ 1 := halfBound.trans (by decide)
  have square : step ^ 2 ≤ step := by
    exact (show step ^ 2 = step * step by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct unitBound stepPositive.le).trans_eq
        (Fraction.Field.mul_one_direct _))
  have small : step < radius ^ 2 / (quadrance + 1) :=
    (Basic.min_le_right _ _).trans_lt selection.accurate
  have paid : (quadrance + 1) * step < radius ^ 2 :=
    (Arithmetic.mul_lt_mul_of_pos_left_direct factorPositive small).trans_eq
      ((Fraction.Field.mul_comm _ _).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ factorPositive.ne'))
  have enlarge : quadrance ≤ quadrance + 1 :=
    (show quadrance = quadrance + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
  have movement : normSq direction * step ^ 2 < radius ^ 2 := by
    rw [← quadrance_eq]
    exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct square nonnegative).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct enlarge stepPositive.le)).trans_lt paid
  exact ⟨selection, ⟨step, rfl, stepPositive, halfBound, movement⟩⟩

/-- One unit-interval endpoint separated from the original unit time by the same positive clock step.

The forward half interval uses addition, and the backward half interval
uses subtraction. No open-interval hypothesis is needed at zero or one.
-/
public def clockEnd (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (step : Fraction.Rational) (positive : 0 < step) (bounded : step ≤ 1 / 2) :
    {value : Fraction.Rational // (0 ≤ value ∧ value ≤ 1) ∧
      (value - time) ^ 2 = step ^ 2 ∧ value ≠ time} := by
  if forward : time ≤ 1 / 2 then
    have upper : time + step ≤ 1 :=
      (Arithmetic.add_le_add_direct forward bounded).trans_eq (by decide)
    have different : time + step ≠ time := by
      intro same
      have zero : step = 0 := (show step = (time + step) - time by ring1).trans
        ((congrArg (fun value : Fraction.Rational => value - time) same).trans (by ring1))
      exact positive.ne' zero
    have lower : 0 ≤ time + step := (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct unit.1 positive.le)
    exact ⟨time + step, ⟨lower, upper⟩, by ring1, different⟩
  else
    have later : 1 / 2 ≤ time := (Basic.le_total time (1 / 2)).resolve_left forward
    have lower : 0 ≤ time - step := Arithmetic.sub_nonneg_direct (bounded.trans later)
    have upper : time - step ≤ 1 :=
      ((Arithmetic.sub_le_sub_left_direct positive.le time).trans_eq (by ring1)).trans unit.2
    have different : time - step ≠ time := by
      intro same
      have zero : step = 0 := (show step = time - (time - step) by ring1).trans
        ((congrArg (fun value : Fraction.Rational => time - value) same).trans (by ring1))
      exact positive.ne' zero
    exact ⟨time - step, ⟨lower, upper⟩, by ring1, different⟩

end Purelib.Geometry.Rational.Affine.Segment
