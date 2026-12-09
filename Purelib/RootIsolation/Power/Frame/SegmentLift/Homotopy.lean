module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Frame.SegmentLift
import Purelib.Polynomial.Winding.Polygon.Comparison.Dominance
public import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Geometry.ClearPath.ClearSegment
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

open Purelib.RootIsolation.Power.Frame.Preparation

/-! The original trace's whole-interval image control compares its
retained powered root polygon with the actual polynomial on the same
ordered base segments. The cached Newton and movement budgets construct
the finite Rouché comparisons without supplied analytic witnesses.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon
open Purelib.Riemann.Branches

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start stop : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start stop}
  {budget : Budget segment degree}

namespace ImageSmall

/-- The retained whole-interval image bound controls the radicand chord's difference from the actual polynomial path.

Both exact endpoint radicands and every intermediate polynomial value
use the original left radicand as their common reference. The complete
base chord is the original affine segment at the interpolated parameter.
-/
theorem chord_error {left right : ClearSheetContinuation.Subdivision.Endpoint}
    (small : ImageSmall budget left right) (ordered : left.parameter ≤ right.parameter)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (Affine.line (polynomial.eval (segment.pointAt left.parameter))
        (polynomial.eval (segment.pointAt right.parameter) - polynomial.eval (segment.pointAt left.parameter)) time -
        polynomial.eval (Affine.line (segment.pointAt left.parameter)
          (segment.pointAt right.parameter - segment.pointAt left.parameter) time)) ≤ 4 * budget.bound := by
  let first := polynomial.eval (segment.pointAt left.parameter)
  let last := polynomial.eval (segment.pointAt right.parameter)
  let chord := Affine.line first (last - first) time
  let actual := polynomial.eval (Affine.line (segment.pointAt left.parameter)
    (segment.pointAt right.parameter - segment.pointAt left.parameter) time)
  have between := Box.coordinate_between
    ⟨Fraction.Order.Basic.le_refl left.parameter, ordered⟩
    ⟨ordered, Fraction.Order.Basic.le_refl right.parameter⟩ inside
  have actualClose := small (left.parameter + time * (right.parameter - left.parameter)) between.1 between.2
  change Gaussian.Norm.Basic.normSq
    (polynomial.eval (segment.pointAt left.parameter) -
      polynomial.eval (segment.pointAt (left.parameter + time * (right.parameter - left.parameter)))) <
        budget.bound at actualClose
  rewrite [segment.pointAt_line] at actualClose
  have lastClose := small right.parameter ordered (Fraction.Order.Basic.le_refl _)
  have chordClose : Gaussian.Norm.Basic.normSq (chord - first) ≤ budget.bound :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
      ((Affine.Segment.normSq_source_sub_line_le first last inside).trans lastClose.le)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via chord first actual).trans
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct chordClose actualClose.le) (by decide)).trans_eq
        (show 2 * (budget.bound + budget.bound) = 4 * budget.bound by ring1))

end ImageSmall

namespace Trace

/-- The actual moved-root chord approximates the polynomial throughout its same original parameter interval.

The same cached Newton centres and selected target label supply the power
residual. The original trace interval supplies its complete polynomial
image bound, and both retained numerical payments give the quarter-margin
squared error without another preparation or subdivision.
-/
theorem move_image_error {left right : ClearSheetContinuation.Subdivision.Endpoint}
    (first : Fibre budget left) (last : Fibre budget right) (move : Move first.frame last.frame)
    (ordered : left.parameter ≤ right.parameter) (small : ImageSmall budget left right) (sheet : Fin degree.value)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      ((Affine.line (Budget.FibreAt.center first sheet)
        (Budget.FibreAt.center last (move.targetIndex sheet) -
          Budget.FibreAt.center first sheet) time) ^ degree.value -
        polynomial.eval (Affine.line (segment.pointAt left.parameter)
          (segment.pointAt right.parameter - segment.pointAt left.parameter) time)) ≤ margin segment / 4 := by
  let radicandChord := Affine.line (polynomial.eval (segment.pointAt left.parameter))
    (polynomial.eval (segment.pointAt right.parameter) - polynomial.eval (segment.pointAt left.parameter)) time
  have rootError := FibreAt.move_power_residual first last move sheet inside
  have imageError := ImageSmall.chord_error small ordered inside
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ radicandChord _).trans
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct rootError imageError) (by decide)).trans
        budget.imageResidualBound_small)

/-- Every original retained move constructs its finite Rouché comparison with the actual polynomial base edge.

The original clear segment supplies the reference quadrance at every
intermediate parameter. Its clipped margin and the internally paid root
error construct the complete synchronized comparison and endpoint facts.
-/
theorem move_homotopy {left right : ClearSheetContinuation.Subdivision.Endpoint}
    (first : Fibre budget left) (last : Fibre budget right) (move : Move first.frame last.frame)
    (ordered : left.parameter ≤ right.parameter) (small : ImageSmall budget left right) (sheet : Fin degree.value) :
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Budget.FibreAt.center first sheet) (Budget.FibreAt.center last (move.targetIndex sheet))
      (segment.pointAt left.parameter) (segment.pointAt right.parameter) := by
  apply Comparison.SegmentHomotopyFormula.of_referenceBounds _ _ _ _ _ _ (margin segment) (margin_positive segment)
  · intro time inside
    have between := Box.coordinate_between
      ⟨Fraction.Order.Basic.le_refl left.parameter, ordered⟩
      ⟨ordered, Fraction.Order.Basic.le_refl right.parameter⟩ inside
    have unit : 0 ≤ left.parameter + time * (right.parameter - left.parameter) ∧
        left.parameter + time * (right.parameter - left.parameter) ≤ 1 :=
      ⟨left.inside.1.trans between.1, between.2.trans right.inside.2⟩
    have lower := segment.clearanceBound_le_eval_normSq
      (segment.pointAt_onCertifiedLine _ unit)
    rewrite [segment.pointAt_line] at lower
    have marginPaid := (Fraction.Order.Field.le_div_iff_pos
      (by decide : (0 : Fraction.Rational) < 4)).mp
        (show margin segment ≤ segment.clearanceBound / 4 from Fraction.Order.Basic.min_le_right _ _)
    exact ((Fraction.Field.mul_comm _ _).trans_le marginPaid).trans lower
  · intro time inside
    have exponent : degree.value - 1 + 1 = degree.value := Nat.Subtraction.sub_add_cancel degree.positive
    have error := move_image_error first last move ordered small sheet inside
    simpa only [-eq_self, -iff_self, Coordinate.coordinatePositivePower_eval, exponent] using error

/-- Following the original stored moves constructs the synchronized homotopy of their same root and base sample words.
-/
private theorem follow_homotopy {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) (sheet : Fin degree.value) :
    Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Budget.FibreAt.center source sheet) (trace.follow sheet).vertices (segment.pointAt first.parameter)
      ((trace.follow sheet).parameters.map fun endpoint => segment.pointAt endpoint.parameter) := by
  induction trace generalizing sheet with
  | nil => exact .nil _ _
  | cons next nextFibre ordered small move remaining ih =>
      exact .cons (move_homotopy _ nextFibre move ordered small sheet) (ih (move.targetIndex sheet))

namespace Lift

/-- The cached powered root path has a constructed finite homotopy to the actual polynomial on its original base path.

Both ordered vertex words come from the same joint trace traversal. Each
original interval reuses its stored move, selected labels, numerical budget
and whole-image control; the caller supplies no comparison certificate.
-/
theorem homotopy {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    {trace : Trace budget first source} {sheet : Fin degree.value} (lifted : Lift source trace sheet) :
    Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      lifted.base lifted.vertices (segment.pointAt first.parameter)
      (lifted.parameters.map fun endpoint => segment.pointAt endpoint.parameter) := by
  rcases lifted with ⟨base, readings, sameBase, sameReadings⟩
  cases sameBase
  cases sameReadings
  exact trace.follow_homotopy sheet

end Lift

end Trace

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget
