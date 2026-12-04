module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch
-- Read the selected original bracket's definition when applying its residual theorem.
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Finite change of normal axis on overlapping original graph patches -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (Bracket)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {normal : Fin 3}

/-- Orienting the original equation preserves the two residual comparisons. -/
private theorem oriented_error {fiber : Fiber box} (secants : AxisSecants equation box fiber.direction)
    (sign : StrictSign secants.range) (time : Rational) {residual : Rational}
    (small : Fraction.abs (equation.eval (fiber.point time)) ≤ residual) :
    -residual ≤ secants.orientedEval (fiber := fiber) sign time ∧
      secants.orientedEval (fiber := fiber) sign time ≤ residual := by
  let value := equation.eval (fiber.point time)
  have above : value ≤ residual := (Basic.le_max_left _ _).trans small
  have below : -value ≤ residual := (Basic.le_max_right _ _).trans small
  cases sign with
  | positive positive =>
    rw [secants.orientedEval_positive (fiber := fiber) positive time]
    exact ⟨(Arithmetic.neg_le_neg_direct below).trans_eq (neg_neg _), above⟩
  | negative negative =>
    rw [secants.orientedEval_negative (fiber := fiber) negative time]
    exact ⟨Arithmetic.neg_le_neg_direct above, below⟩

/-- A graph's finite lift of an original observation preserves every transverse coordinate exactly. -/
public theorem liftAt_project_transverse (patch : Patch equation box normal) {point : Fin 3 → Rational}
    (inside : box.Contains point) (depth : Nat) (axis : Fin 3) (transverse : axis ≠ normal) :
    patch.liftAt (patch.project point) (patch.project_inside inside) depth axis = point axis := by
  let tag := patch.project point
  let base := patch.project_inside inside
  let fiber := patch.fiber tag base
  let saved := patch.selectedBracket tag base depth
  rw [patch.liftAt_eq_fiber]
  exact (fiber.point_transverse saved.interval.lower axis transverse).trans
    ((fiber.point_transverse (point normal) axis transverse).symm.trans (patch.fiber_project_point inside axis))

/-- The original residual moves the normal clock by at most its ratio to the original signed secant margin. -/
public theorem bracket_near_projected (patch : Patch equation box normal) {point : Fin 3 → Rational}
    (inside : box.Contains point) {residual : Rational} (small : Fraction.abs (equation.eval point) ≤ residual)
    (depth : Nat) :
    let saved := patch.selectedBracket (patch.project point) (patch.project_inside inside) depth
    let padding := residual / patch.orientation.margin
    saved.interval.lower - padding ≤ point normal ∧ point normal ≤ saved.interval.upper + padding := by
  let tag := patch.project point
  let base := patch.project_inside inside
  let fiber := patch.fiber tag base
  let secants := patch.tests.secants normal
  let initial := patch.bracket tag base
  let read := secants.orientedEval (fiber := fiber) patch.orientation
  have normalInside : initial.interval.Contains (point normal) := by
    rw [patch.bracket_interval]
    exact inside normal
  have original : equation.eval (fiber.point (point normal)) = equation.eval point :=
    equation.eval_congr _ _ (patch.fiber_project_point inside)
  have signed := oriented_error (fiber := fiber) secants patch.orientation (point normal) (original.symm ▸ small)
  have error : 0 - residual ≤ read (point normal) ∧ read (point normal) ≤ 0 + residual := by
    rw [show (0 : Rational) - residual = -residual by ring1, zero_add]
    exact signed
  have secant (first last : Rational) (firstInside : initial.interval.Contains first)
      (lastInside : initial.interval.Contains last) (ordered : first < last) :
      (last - first) * patch.orientation.margin ≤ read last - read first := by
    rw [patch.bracket_interval] at firstInside lastInside
    exact oriented_gap_floor (fiber := fiber) secants patch.orientation firstInside lastInside ordered.le
  dsimp only [selectedBracket]
  exact initial.contains_of_residual patch.orientation.margin patch.orientation.margin_pos secant
    (point normal) normalInside residual ((Arithmetic.abs_nonneg_direct _).trans small) error depth

/-- The exact original lower graph sample is within its bracket width and the paid normal displacement. -/
public theorem liftAt_gap_of_residual (patch : Patch equation box normal) {point : Fin 3 → Rational}
    (inside : box.Contains point) {residual : Rational} (small : Fraction.abs (equation.eval point) ≤ residual)
    (depth : Nat) :
    let tag := patch.project point
    let base := patch.project_inside inside
    Fraction.abs (patch.liftAt tag base depth normal - point normal) ≤
      (patch.selectedBracket tag base depth).interval.width + residual / patch.orientation.margin := by
  let tag := patch.project point
  let base := patch.project_inside inside
  let saved := patch.selectedBracket tag base depth
  let padding := residual / patch.orientation.margin
  let time := point normal
  have near := patch.bracket_near_projected inside small depth
  have first : saved.interval.lower - time ≤ padding := by
    have weak := Arithmetic.sub_le_sub_left_direct near.1 saved.interval.lower
    exact weak.trans_eq (by ring1)
  have width : saved.interval.width = saved.interval.upper - saved.interval.lower := rfl
  have last : -(saved.interval.lower - time) ≤ saved.interval.width + padding := by
    have weak := Arithmetic.sub_le_sub_right_direct near.2 saved.interval.lower
    rw [width]
    exact (show -(saved.interval.lower - time) = time - saved.interval.lower by ring1).trans_le
      (weak.trans_eq (by ring1))
  have nonnegative := Arithmetic.add_le_add_direct saved.interval.width_nonneg (show padding ≤ padding from le_rfl)
  rw [zero_add] at nonnegative
  dsimp only
  rw [patch.liftAt_height]
  exact Basic.max_le (first.trans nonnegative) last

/-- The computable cost of re-lifting an original observation on the selected coordinate. -/
@[expose] public def liftAtAllowance (patch : Patch equation box normal) (residual : Rational) (depth : Nat)
    (axis : Fin 3) : Rational :=
  if axis = normal then
    (1 / 2 : Rational) ^ depth * (box.axis normal).width + residual / patch.orientation.margin
  else 0

/-- The graph allowance uses its exact normal width and residual-to-secant ratio. -/
public theorem liftAtAllowance_eq (patch : Patch equation box normal) (residual : Rational) (depth : Nat)
    (axis : Fin 3) :
    patch.liftAtAllowance residual depth axis =
      if axis = normal then
        (1 / 2 : Rational) ^ depth * (box.axis normal).width + residual / patch.orientation.margin
      else 0 := (rfl)

/-- The original projected lift pays only on its own normal coordinate. -/
public theorem liftAtAllowance_covers (patch : Patch equation box normal) {point : Fin 3 → Rational}
    (inside : box.Contains point) {residual : Rational} (small : Fraction.abs (equation.eval point) ≤ residual)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs (patch.liftAt (patch.project point) (patch.project_inside inside) depth axis - point axis) ≤
      patch.liftAtAllowance residual depth axis := by
  unfold liftAtAllowance
  by_cases same : axis = normal
  · subst axis
    rw [ite_eq_left rfl]
    have paid := patch.liftAt_gap_of_residual inside small depth
    dsimp only at paid
    rw [patch.selectedBracket_width] at paid
    exact paid
  · rw [ite_eq_right same, patch.liftAt_project_transverse inside depth axis same, sub_self]
    decide +kernel

/-- Both graph lifts through a common original observation have the same transverse readbacks where applicable.

The whole original coordinate discrepancy is paid by their two retained
normal clock widths and shared value residual. The selected axes may differ.
-/
public theorem overlap_liftAt_le (first : Patch equation box normal) {other : Box} {otherNormal : Fin 3}
    (last : Patch equation other otherNormal) {point : Fin 3 → Rational}
    (inFirst : box.Contains point) (inLast : other.Contains point)
    {residual : Rational} (small : Fraction.abs (equation.eval point) ≤ residual) (firstDepth lastDepth : Nat)
    (axis : Fin 3) :
    let firstPoint := first.liftAt (first.project point) (first.project_inside inFirst) firstDepth
    let lastPoint := last.liftAt (last.project point) (last.project_inside inLast) lastDepth
    Fraction.abs (firstPoint axis - lastPoint axis) ≤
      first.liftAtAllowance residual firstDepth axis + last.liftAtAllowance residual lastDepth axis := by
  let left := first.liftAt (first.project point) (first.project_inside inFirst) firstDepth axis
  let right := last.liftAt (last.project point) (last.project_inside inLast) lastDepth axis
  let center := point axis
  have sum := abs_add_le_direct (left - center) (center - right)
  rw [show left - center + (center - right) = left - right by ring1, abs_sub_comm_direct center right] at sum
  exact sum.trans (Arithmetic.add_le_add_direct (first.liftAtAllowance_covers inFirst small firstDepth axis)
    (last.liftAtAllowance_covers inLast small lastDepth axis))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
