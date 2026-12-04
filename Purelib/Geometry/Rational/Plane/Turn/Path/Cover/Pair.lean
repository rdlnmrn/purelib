module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.Polynomial.Dense.Rational.Sign.Pair.Resolution
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Grid.CentralThird
import Purelib.Tactic.Ring

/-!
# Coordinate covers from a cleared pair

A positive clearance of the original coordinate pair supplies finite
whole-cell half-plane certificates without computing a Cauchy event scan.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Cover

open Purelib
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Grid
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.Sign.Pair.Resolution

/-- Build a strict coordinate cell below the original pair-resolution radius. -/
private def pairCell {edge : PolynomialEdge} {root interval : Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart root)
    (refines : interval.Refines root) (proper : interval.lower < interval.upper)
    (widthSmall : interval.upper - interval.lower < min 1 (pairResolutionRadiusSq clearance)) :
    Cover edge interval := by
  have radius : Interval.Radius.sampleRadiusSq interval interval.lower < pairResolutionRadiusSq clearance :=
    Interval.Radius.Partition.radius_lt_of_width_lt proper widthSmall
  have resolution := pairResolution_of_refined_radiusSq clearance refines radius
  if real : Bounds.Lipschitz.denseEvalSqLipschitzBound edge.realPart interval *
      Interval.Radius.sampleRadiusSq interval interval.lower < edge.realPart.eval interval.lower ^ 2 then
    exact .cell (.real ⟨interval.lower, ⟨le_rfl, interval.valid⟩, real⟩)
  else
    have imaginary := second_margin_of_first_unresolved (clearance.restrict refines) resolution real
    exact .cell (.imaginary ⟨interval.lower, ⟨le_rfl, interval.valid⟩, imaginary⟩)

/-- Recursively retain early strict-coordinate cells at the original path parameters. -/
private def pairAtDepth
    {edge : PolynomialEdge} {root : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart root)
    (fuel : Nat) (interval : Data.Rat.Interval.Bounds)
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (sufficient : (2 / 3 : Fraction.Rational) ^ fuel *
      (interval.upper - interval.lower) <
        min 1 (pairResolutionRadiusSq clearance)) :
    Cover edge interval := open Purelib.Algebra.Field
      in by
  induction fuel generalizing interval with
  | zero =>
      exact pairCell clearance refines proper
        (by
            simpa only [pow_zero, Fraction.Field.one_mul]
              using sufficient)
  | succ fuel inductionHypothesis =>
      if real : Bounds.Lipschitz.denseEvalSqLipschitzBound edge.realPart interval *
          Interval.Radius.sampleRadiusSq interval interval.lower < edge.realPart.eval interval.lower ^ 2 then
        exact .cell (.real ⟨interval.lower, ⟨le_rfl, interval.valid⟩, real⟩)
      else if imaginary : Bounds.Lipschitz.denseEvalSqLipschitzBound edge.imagPart interval *
          Interval.Radius.sampleRadiusSq interval interval.lower < edge.imagPart.eval interval.lower ^ 2 then
        exact .cell (.imaginary ⟨interval.lower, ⟨le_rfl, interval.valid⟩, imaginary⟩)
      else
        let cut := CentralThird.centralLower
          interval.lower interval.upper
        have bounds := CentralThird.centralBounds proper
        have cutLower : interval.lower < cut := by
          simpa only [cut] using bounds.1
        have cutUpper : cut < interval.upper := by
          exact (by simpa only [cut] using bounds.2.1.trans bounds.2.2)
        let leftInterval : Data.Rat.Interval.Bounds :=
          { lower := interval.lower
            upper := cut
            valid := cutLower.le }
        let rightInterval : Data.Rat.Interval.Bounds :=
          { lower := cut
            upper := interval.upper
            valid := cutUpper.le }
        have leftRefines : leftInterval.Refines root :=
          ⟨refines.1, cutUpper.le.trans refines.2⟩
        have rightRefines : rightInterval.Refines root :=
          ⟨refines.1.trans cutLower.le, refines.2⟩
        have widthPositive : 0 < interval.upper - interval.lower :=
          Arithmetic.sub_pos_direct proper
        have leftContraction :
            leftInterval.upper - leftInterval.lower ≤
              (2 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower) := by
          dsimp only [leftInterval, cut]
          simp only [CentralThird.centralLower,
            Fraction.Arithmetic.normalizedAdd_eq,
            Fraction.Arithmetic.normalizedDiv_eq,
            Fraction.Arithmetic.normalizedSub_eq]
          have scaled :=
            Arithmetic.mul_le_mul_of_nonneg_right_direct
              (show (1 / 3 : Fraction.Rational) ≤ 2 / 3 by decide)
              widthPositive.le
          calc
            interval.lower + (interval.upper - interval.lower) / 3 -
                  interval.lower =
                (1 / 3 : Fraction.Rational) *
                  (interval.upper - interval.lower) := by
              rw [ExplicitField.div_eq_mul_inv,
                ExplicitField.div_eq_mul_inv]
              ring1
            _ ≤ (2 / 3 : Fraction.Rational) *
                  (interval.upper - interval.lower) := scaled
        have rightContraction :
            rightInterval.upper - rightInterval.lower =
              (2 / 3 : Fraction.Rational) *
                (interval.upper - interval.lower) := by
          dsimp only [rightInterval, cut]
          simp only [CentralThird.centralLower,
            Fraction.Arithmetic.normalizedAdd_eq,
            Fraction.Arithmetic.normalizedDiv_eq,
            Fraction.Arithmetic.normalizedSub_eq]
          have scaled : (3 : Fraction.Rational) *
              ((interval.upper - interval.lower) / 3) =
                interval.upper - interval.lower := by
            rw [Fraction.Field.mul_comm]
            exact Fraction.Field.div_mul_cancel_of_ne
              (interval.upper - interval.lower) 3 (by decide)
          rw [CentralThird.sub_add_eq_twice_of_three_mul
            interval.lower interval.upper
            ((interval.upper - interval.lower) / 3) scaled]
          rw [ExplicitField.div_eq_mul_inv,
            ExplicitField.div_eq_mul_inv]
          ring1
        have powerNonnegative : 0 ≤ (2 / 3 : Fraction.Rational) ^ fuel :=
          Arithmetic.pow_nonneg_direct (by decide) fuel
        have leftSufficient : (2 / 3 : Fraction.Rational) ^ fuel *
            (leftInterval.upper - leftInterval.lower) <
              min 1 (pairResolutionRadiusSq clearance) := by
          calc
            (2 / 3 : Fraction.Rational) ^ fuel *
                (leftInterval.upper - leftInterval.lower) ≤
                (2 / 3 : Fraction.Rational) ^ fuel *
                  ((2 / 3 : Fraction.Rational) *
                    (interval.upper - interval.lower)) :=
              Arithmetic.mul_le_mul_of_nonneg_left_direct
                leftContraction powerNonnegative
            _ = (2 / 3 : Fraction.Rational) ^ Nat.succ fuel *
                (interval.upper - interval.lower) := by
              rw [pow_succ]
              ring1
            _ < min 1 (pairResolutionRadiusSq clearance) :=
              sufficient
        have rightSufficient : (2 / 3 : Fraction.Rational) ^ fuel *
            (rightInterval.upper - rightInterval.lower) <
              min 1 (pairResolutionRadiusSq clearance) := by
          rw [rightContraction]
          calc
            (2 / 3 : Fraction.Rational) ^ fuel *
                ((2 / 3 : Fraction.Rational) *
                  (interval.upper - interval.lower)) =
                (2 / 3 : Fraction.Rational) ^ Nat.succ fuel *
                  (interval.upper - interval.lower) := by
              rw [pow_succ]
              ring1
            _ < min 1 (pairResolutionRadiusSq clearance) :=
              sufficient
        exact .split cut cutLower cutUpper
          (inductionHypothesis leftInterval leftRefines cutLower leftSufficient)
          (inductionHypothesis rightInterval rightRefines cutUpper rightSufficient)

/-- Construct a finite coordinate cover from the original positive pair clearance.

The retained edge and interval are unchanged. Each successful whole-cell sign
certificate stops its branch, while pair clearance guarantees termination.
-/
public def ofPairClearance
    {edge : PolynomialEdge} {root : Data.Rat.Interval.Bounds}
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart root)
    (proper : root.lower < root.upper) :
    Cover edge root := open Purelib.Algebra.Field in by
  let leafWidth := min 1
    (pairResolutionRadiusSq clearance)
  have leafWidthPositive : 0 < leafWidth :=
    Fraction.Order.Basic.lt_min (by decide)
      (pairResolutionRadiusSq_pos clearance)
  let depth := Data.Rat.Geometric.Depth.geometricDepth
    (root.upper - root.lower) (leafWidth / 2)
  have geometric : (2 / 3 : Fraction.Rational) ^ depth *
      (root.upper - root.lower) ≤ leafWidth / 2 := by
    simpa only [depth] using Data.Rat.Geometric.Depth.geometricDepth_sufficient
      (width := root.upper - root.lower) (epsilon := leafWidth / 2)
      (Arithmetic.sub_pos_direct proper).le
      (Fraction.Order.Field.div_pos_direct leafWidthPositive (by decide))
  have halfBelow : leafWidth / 2 < leafWidth := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct
      (show (1 / 2 : Fraction.Rational) < 1 by decide) leafWidthPositive
    rw [ExplicitField.div_eq_mul_inv]
    have halfInverse : (2 : Fraction.Rational)⁻¹ = 1 / 2 := by
      rw [ExplicitField.div_eq_mul_inv]
      exact (Fraction.Field.one_mul _).symm
    rw [halfInverse]
    simpa only [Fraction.Field.mul_comm,
      Fraction.Field.one_mul] using scaled
  exact pairAtDepth clearance depth root ⟨le_rfl, le_rfl⟩ proper
    (by simpa only [leafWidth] using geometric.trans_lt halfBelow)

end Purelib.Geometry.Rational.Plane.Turn.Path.Cover
