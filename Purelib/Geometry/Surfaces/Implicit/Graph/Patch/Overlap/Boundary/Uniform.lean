module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Envelope
import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

/-! # Construct the projected strip budget from the original polynomial secants -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {triangle : Triangle} {side : Fin 3}

/-- A subclock moves along the same original source segment between the retained endpoint projections. -/
private theorem project_subclock (edge : Subedge patch triangle side) {point : Fin 3 → Rational}
    {clock : Rational} (onSide : patch.project point = triangle.edge side (edge.originalClock clock)) :
    patch.project point =
      affineCombination (1 - clock) (patch.project edge.start) clock (patch.project edge.finish) := by
  rw [onSide, originalClock, edge_affine_subclock, edge.project_start, edge.project_finish]

/-- A coordinate on the original segment stays within the corresponding endpoint span. -/
private theorem affine_abs_sub_le {first last middle clock : Rational} (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (along : middle = (1 - clock) * first + clock * last) :
    Fraction.abs (middle - first) ≤ Fraction.abs (last - first) := by
  rw [along, show (1 - clock) * first + clock * last - first = clock * (last - first) by ring1,
    abs_mul_direct, abs_of_nonnegative lower]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct upper (Arithmetic.abs_nonneg_direct _)).trans_eq (one_mul _)

/-- The original polynomial, signed pivot and actual subedge construct the uniform projected width.

The original two transverse spans and the two equation residual
allowances bound the normal displacement via the original fiber
secants. The retained quadratic coefficient then supplies a Taylor
remainder for every original point on this exact subedge.
-/
public def prepareBound (edge : Subedge patch triangle side) (ranges : DerivativeRanges equation box)
    (residual : Rational) (residualNonnegative : 0 ≤ residual) : Bound edge ranges residual := by
  let first := edge.start
  let last := edge.finish
  let axes := graphAxes normal
  let x := Fraction.abs (last axes.t - first axes.t)
  let y := Fraction.abs (last axes.r - first axes.r)
  let saved := patch.tests.secants
  let magnitude := fun axis => (saved axis).range.magnitude
  let anchorResidual := Fraction.abs (equation.eval first)
  let totalResidual := residual + anchorResidual
  let height := (totalResidual + (x * magnitude axes.t + y * magnitude axes.r)) / patch.orientation.margin
  let diameter := max x (max y height)
  let radius := maximum (fun axis => (box.axis axis).magnitude)
  let coefficient := equation.secantWidthCoefficient radius
  let totalCoefficient := coefficient 0 + coefficient 1 + coefficient 2
  let middleError := (totalResidual + totalCoefficient * diameter ^ 2) / patch.orientation.margin
  have radiusNonnegative : 0 ≤ radius := maximum_nonnegative _
  have coefficientNonnegative (axis : Fin 3) : 0 ≤ coefficient axis :=
    (equation.secantWidthCoefficient_order axis radiusNonnegative le_rfl).1
  have totalCoefficientNonnegative : 0 ≤ totalCoefficient :=
    (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
        (coefficientNonnegative 0) (coefficientNonnegative 1)) (coefficientNonnegative 2))
  have totalResidualNonnegative : 0 ≤ totalResidual :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct residualNonnegative (Arithmetic.abs_nonneg_direct _))
  have middleNonnegative : 0 ≤ middleError := Field.div_nonneg_direct
    ((show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct totalResidualNonnegative
        (Arithmetic.mul_nonneg_direct totalCoefficientNonnegative (Arithmetic.sq_nonneg_direct _))))
    patch.orientation.margin_pos.le
  refine ⟨middleError, Fraction.abs (sampleError ranges normal first last), rfl, middleNonnegative, ?_⟩
  intro clock lower upper point inside onSide small
  have along := edge.project_subclock onSide
  have xPaid : Fraction.abs (point axes.t - first axes.t) ≤ x :=
    affine_abs_sub_le lower upper (congrArg Point.x along)
  have yPaid : Fraction.abs (point axes.r - first axes.r) ≤ y :=
    affine_abs_sub_le lower upper (congrArg Point.y along)
  let fiber := patch.fiber (patch.project point) (patch.project_inside inside)
  have valueRead : equation.eval (fiber.point (point normal)) = equation.eval point :=
    equation.eval_congr _ _ (patch.fiber_project_point inside)
  have fiberSmall : Fraction.abs (equation.eval (fiber.point (point normal))) ≤ residual := by
    rw [valueRead]
    exact small
  have heightPaid := abs_normalGap_le saved (lastFiber := fiber) patch.orientation edge.start_inside
    (inside normal) (firstResidual := anchorResidual) (lastResidual := residual) le_rfl fiberSmall
  have baseX : fiber.base axes.t = point axes.t := ite_eq_left rfl
  have baseY : fiber.base axes.r = point axes.r := ite_eq_right (Ne.symm (graphAxes_distinct normal).1)
  change Fraction.abs (point normal - first normal) ≤ (residual + anchorResidual +
    (Fraction.abs (fiber.base axes.t - first axes.t) * magnitude axes.t +
      Fraction.abs (fiber.base axes.r - first axes.r) * magnitude axes.r)) / patch.orientation.margin at heightPaid
  rw [baseX, baseY] at heightPaid
  have zPaid : Fraction.abs (point normal - first normal) ≤ height :=
    heightPaid.trans (Field.divide_mono (Arithmetic.add_le_add_direct le_rfl (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct xPaid (saved axes.t).range.magnitude_nonneg)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct yPaid (saved axes.r).range.magnitude_nonneg)))
      patch.orientation.margin_pos)
  have gaps (axis : Fin 3) : Fraction.abs (point axis - first axis) ≤ diameter := by
    rcases graphAxes_complete normal axis with same | same | same
    · rw [same]
      exact xPaid.trans (Basic.le_max_left _ _)
    · rw [same]
      exact yPaid.trans ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _))
    · rw [same]
      exact zPaid.trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))
  exact abs_sampleError_le_quadratic ranges normal edge.start_inside inside (le_maximum _) gaps
    patch.orientation.margin_pos (patch.orientation.margin_le_abs (patch.gradient_pivot_mem ranges edge.start_inside))
    le_rfl small

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge
