module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Motion
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Quantitative comparison at a shared trim clock -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal axis : Fin 3}

/-- Original surface and trim residual changes control the transverse gap at one shared base clock.

The points use the same chart and agree on the remaining transverse
coordinate. Taking the retained trim slope's positive distance from
zero pays for the displacement between either pair of finite samples.
-/
public theorem abs_trimAxisGap_le (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (transverse : axis ≠ normal) (direction : StrictSign (patch.trimSlopeRange ranges axis))
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate) :
    Fraction.abs (last axis - first axis) ≤
      (Fraction.abs (trim.eval last - trim.eval first) +
        Fraction.abs (equation.eval last - equation.eval first) *
          (patch.trimResidualRange ranges).magnitude) / direction.margin := by
  have sharedClock (clock : Bool) (signed : StrictSign (patch.trimSlopeRange ranges (Trim.solvingAxis normal clock)))
      (same : first (Trim.clockAxis normal clock) = last (Trim.clockAxis normal clock)) :
      Fraction.abs (last (Trim.solvingAxis normal clock) - first (Trim.solvingAxis normal clock)) ≤
        (Fraction.abs (trim.eval last - trim.eval first) + Fraction.abs (equation.eval last - equation.eval first) *
          (patch.trimResidualRange ranges).magnitude) / signed.margin := by
    have paid := patch.abs_trim_solve_step_le ranges clock signed firstInside lastInside
    dsimp only at paid
    rw [same, sub_self, show Fraction.abs (0 : Rational) = 0 by decide +kernel, zero_mul, add_zero] at paid
    exact paid
  rcases graphAxes_complete normal axis with firstAxis | secondAxis | dependent
  · subst axis
    exact sharedClock false direction
      (agree _ (graphAxes_distinct normal).1.symm (graphAxes_distinct normal).2.2)
  · subst axis
    exact sharedClock true direction
      (agree _ (graphAxes_distinct normal).1 (graphAxes_distinct normal).2.1)
  · exact (transverse dependent).elim

/-- The finite residual bound also controls the normal gap through the same original graph.

This estimates both coordinates of independently approximated trim
points at one shared base clock. The two original surface residuals
pay the normal displacement and the original trim residual change
pays the transverse displacement.
-/
public theorem abs_trimNormalGap_le (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (transverse : axis ≠ normal) (direction : StrictSign (patch.trimSlopeRange ranges axis))
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate) :
    let slip := (Fraction.abs (trim.eval last - trim.eval first) +
      Fraction.abs (equation.eval last - equation.eval first) *
        (patch.trimResidualRange ranges).magnitude) / direction.margin
    Fraction.abs (last normal - first normal) ≤
      (Fraction.abs (equation.eval last) + Fraction.abs (equation.eval first) +
        slip * (patch.tests.secants axis).range.magnitude) / patch.orientation.margin := by
  let axes := graphAxes normal
  let fiber := patch.fiber (patch.project last) (patch.project_inside lastInside)
  let secants := patch.tests.secants
  let magnitude := fun coordinate => (secants coordinate).range.magnitude
  let gap := fun coordinate => Fraction.abs (last coordinate - first coordinate)
  have restored := patch.fiber_project_point lastInside
  have onFiber := (equation.eval_congr _ _ restored).symm
  have retained : Fraction.abs (equation.eval (fiber.point (last normal))) ≤
      Fraction.abs (equation.eval last) := (congrArg Fraction.abs onFiber).ge
  have height := abs_normalGap_le (lastFiber := fiber) secants patch.orientation firstInside
    (lastInside normal) (firstResidual := Fraction.abs (equation.eval first)) le_rfl retained
  have baseRead (coordinate : Fin 3) (different : coordinate ≠ normal) :
      fiber.base coordinate = last coordinate :=
    (fiber.point_transverse (last normal) coordinate different).symm.trans (restored coordinate)
  have transverseSum : gap axes.t * magnitude axes.t + gap axes.r * magnitude axes.r = gap axis * magnitude axis := by
    have zeroAbs : Fraction.abs (0 : Rational) = 0 := by decide
    rcases graphAxes_complete normal axis with t | r | n
    · rewrite [t]
      have different : axes.r ≠ axis := by
        rewrite [t]
        exact Ne.symm (graphAxes_distinct normal).1
      have fixed := (agree axes.r different (graphAxes_distinct normal).2.2).symm
      unfold gap
      rewrite [fixed, sub_self, zeroAbs, zero_mul, add_zero]
      rfl
    · rewrite [r]
      have different : axes.t ≠ axis := by
        rewrite [r]
        exact (graphAxes_distinct normal).1
      have fixed := (agree axes.t different (graphAxes_distinct normal).2.1).symm
      unfold gap
      rewrite [fixed, sub_self, zeroAbs, zero_mul, zero_add]
      rfl
    · exact (transverse n).elim
  dsimp only at height
  rewrite [baseRead axes.t (graphAxes_distinct normal).2.1, baseRead axes.r (graphAxes_distinct normal).2.2]
    at height
  change _ ≤ (_ + (gap axes.t * magnitude axes.t + gap axes.r * magnitude axes.r)) /
    patch.orientation.margin at height
  rewrite [transverseSum] at height
  dsimp only
  apply height.trans
  apply (Field.div_le_iff_pos patch.orientation.margin_pos).mpr
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ patch.orientation.margin_pos.ne']
  exact Arithmetic.add_le_add_direct le_rfl
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (patch.abs_trimAxisGap_le ranges transverse direction firstInside lastInside agree)
      (secants axis).range.magnitude_nonneg)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
