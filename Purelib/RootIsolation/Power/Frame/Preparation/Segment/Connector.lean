module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Comparison
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
import Purelib.Polynomial.Winding.Polygon.Comparison.Dominance
public import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Residual
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-! Original fibres prepared on consecutive clear segments can have different
radii. Their retained root-program comparison controls a connector between
the actual cached centres, using the larger original radius and its paid
Newton residual. The connector projects to the constant original base point.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.FibreAt

open Purelib.RootIsolation.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon
open Purelib.Approximation.Gaussian.Equivalence

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start finish otherStart otherFinish : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start finish}
  {otherSegment : Geometry.ClearPath.ClearSegment polynomial baseAmbient otherStart otherFinish}
  {budget : Segment.Budget segment degree} {other : Segment.Budget otherSegment degree}
  {parameter : Gaussian.Basic.Canonical}
  {lower : segment.clearanceBound ≤ Gaussian.Norm.Basic.normSq parameter}
  {otherLower : otherSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq parameter}

/-- The complete connector between equivalent retained roots has a positive bound from their original radii.

Both centres lie in the larger original three-radius square. Its retained
root-coordinate bound applies throughout the actual affine chord; the
minimum keeps the bound independent of which original radius is larger.
-/
theorem connector_normSq_lower (first : Preparation.Budget.FibreAt budget parameter lower)
    (last : Preparation.Budget.FibreAt other parameter otherLower)
     (index lastIndex : Fin degree.value)
    (equivalent : NamedEquivalent ((first.frame.owners index).value first.original.1).name
      ((last.frame.owners lastIndex).value last.original.1).name)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    min budget.rootQuadranceFloor other.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (first.center index) (last.center lastIndex - first.center index) time) := by
  rcases Fraction.Order.Basic.le_total other.radius budget.radius with radiusLe | radiusLe
  · have sourceInside := (Box.Square.Centered.Affine.centeredSquare (first.center index) (3 * budget.radius)
        (Order.Arithmetic.mul_nonneg_direct (by decide) budget.radius_positive.le)).contains_center
    rewrite [Box.CenteredSquare.centeredSquare_center] at sourceInside
    exact (Fraction.Order.Basic.min_le_left _ _).trans
      (ScalarBudget.FibreAt.near_center_normSq_lower (budget := budget) first index
        (Box.contains_line sourceInside
          (Preparation.Budget.FibreAt.centres_close_of_equivalent
            first last radiusLe index lastIndex equivalent) inside))
  · have targetInside := (Box.Square.Centered.Affine.centeredSquare (last.center lastIndex) (3 * other.radius)
        (Order.Arithmetic.mul_nonneg_direct (by decide) other.radius_positive.le)).contains_center
    rewrite [Box.CenteredSquare.centeredSquare_center] at targetInside
    exact (Fraction.Order.Basic.min_le_right _ _).trans
      (ScalarBudget.FibreAt.near_center_normSq_lower (budget := other) last lastIndex
        (Box.contains_line (Preparation.Budget.FibreAt.centres_close_of_equivalent
          last first radiusLe lastIndex index equivalent.symm)
          targetInside inside))

/-- Equal original radicands preserve the complete retained connector's coordinate lower bound. -/
theorem connector_normSq_lower_of_eq {target : Gaussian.Basic.Canonical}
    {targetLower : otherSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq target}
    (first : Preparation.Budget.FibreAt budget parameter lower)
    (last : Preparation.Budget.FibreAt other target targetLower)
    (sameParameter : parameter = target) (index lastIndex : Fin degree.value)
    (equivalent : NamedEquivalent ((first.frame.owners index).value first.original.1).name
      ((last.frame.owners lastIndex).value last.original.1).name)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    min budget.rootQuadranceFloor other.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (first.center index) (last.center lastIndex - first.center index) time) := by
  cases sameParameter
  exact connector_normSq_lower first last index lastIndex equivalent inside

/-- The larger original preparation radius pays the powered connector's constant-radicand error. -/
private theorem connector_error (first : Preparation.Budget.FibreAt budget parameter lower)
    (last : Preparation.Budget.FibreAt other parameter otherLower)
    (radiusLe : other.radius ≤ budget.radius) (index lastIndex : Fin degree.value)
    (equivalent : NamedEquivalent ((first.frame.owners index).value first.original.1).name
      ((last.frame.owners lastIndex).value last.original.1).name)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      ((Affine.line (first.center index) (last.center lastIndex - first.center index) time) ^ degree.value -
        parameter) ≤ margin segment / 4 := by
  have residual := Segment.Budget.FibreAt.power_residual_of_centres
    (segment := segment) (otherSegment := otherSegment) first last radiusLe index lastIndex
    (Preparation.Budget.FibreAt.centres_close_of_equivalent
            first last radiusLe index lastIndex equivalent) inside
  rewrite [Affine.Segment.line_self] at residual
  have marginPaid := (Fraction.Order.Field.le_div_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))).mp budget.residualBound_small
  apply (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct residual (by decide)).trans
    ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 4) (n := 64) (by decide))
      (Order.Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 4096) (by decide)).le budget.residualBound_positive.le)).trans
          marginPaid)

/-- Equivalent retained roots construct the finite connector comparison over their same original base point.

The radius comparison is decided internally. The larger original budget
pays the complete chord residual, and its own radicand lower bound supplies
reference clearance. Both fibres, selected labels and name comparisons
remain the original inputs; no root preparation is repeated.
-/
theorem connector_homotopy (first : Preparation.Budget.FibreAt budget parameter lower)
    (last : Preparation.Budget.FibreAt other parameter otherLower)
    (index lastIndex : Fin degree.value)
    (equivalent : NamedEquivalent ((first.frame.owners index).value first.original.1).name
      ((last.frame.owners lastIndex).value last.original.1).name)
    (point : Gaussian.Basic.Canonical) (same : polynomial.eval point = parameter) :
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (first.center index) (last.center lastIndex) point point := by
  have exponent : degree.value - 1 + 1 = degree.value := Nat.Subtraction.sub_add_cancel degree.positive
  rcases Fraction.Order.Basic.le_total other.radius budget.radius with radiusLe | radiusLe
  · apply Comparison.SegmentHomotopyFormula.of_referenceBounds _ _ _ _ _ _
      (margin segment) (margin_positive segment)
    · intro time _
      rewrite [Affine.Segment.line_self, same]
      have paid := (Fraction.Order.Field.le_div_iff_pos
        (by decide : (0 : Fraction.Rational) < 4)).mp
          (show margin segment ≤ segment.clearanceBound / 4 from Fraction.Order.Basic.min_le_right _ _)
      exact ((Fraction.Field.mul_comm _ _).trans_le paid).trans lower
    · intro time inside
      rewrite [Coordinate.coordinatePositivePower_eval, exponent, Affine.Segment.line_self, same]
      exact connector_error first last radiusLe index lastIndex equivalent inside
  · apply Comparison.SegmentHomotopyFormula.of_referenceBounds _ _ _ _ _ _
      (margin otherSegment) (margin_positive otherSegment)
    · intro time _
      rewrite [Affine.Segment.line_self, same]
      have paid := (Fraction.Order.Field.le_div_iff_pos
        (by decide : (0 : Fraction.Rational) < 4)).mp
          (show margin otherSegment ≤ otherSegment.clearanceBound / 4 from Fraction.Order.Basic.min_le_right _ _)
      exact ((Fraction.Field.mul_comm _ _).trans_le paid).trans otherLower
    · intro time inside
      rewrite [Coordinate.coordinatePositivePower_eval, exponent, Affine.Segment.line_self, same]
      have reversedInside : 0 ≤ 1 - time ∧ 1 - time ≤ 1 := by
        constructor
        · exact Order.Arithmetic.sub_nonneg_direct inside.2
        · exact (Order.Arithmetic.sub_le_sub_direct
            (Fraction.Order.Basic.le_refl (1 : Fraction.Rational)) inside.1).trans_eq
              (by ring1)
      have error := connector_error last first radiusLe lastIndex index equivalent.symm reversedInside
      rewrite [Affine.Segment.line_reverse] at error
      exact error

/-- Equality of the original endpoint radicands transports the same retained connector comparison.

The endpoint fibres and their selected root names remain the original
owners. Equality elimination only identifies their common polynomial
value; the connector still joins their actual cached centres.
-/
theorem connector_homotopy_of_eq {target : Gaussian.Basic.Canonical}
    {targetLower : otherSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq target}
    (first : Preparation.Budget.FibreAt budget parameter lower)
    (last : Preparation.Budget.FibreAt other target targetLower)
    (sameParameter : parameter = target) (index lastIndex : Fin degree.value)
    (equivalent : NamedEquivalent ((first.frame.owners index).value first.original.1).name
      ((last.frame.owners lastIndex).value last.original.1).name)
    (point : Gaussian.Basic.Canonical) (same : polynomial.eval point = parameter) :
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (first.center index) (last.center lastIndex) point point := by
  cases sameParameter
  exact connector_homotopy first last index lastIndex equivalent point same

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.FibreAt
