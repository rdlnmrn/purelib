module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Rational variation of finite lifts through one original implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {normal : Fin 3}

/-- The same transverse parameter selects the same original graph sample. -/
public theorem liftAt_eq_of_tag_eq (patch : Patch equation box normal) {first last : Point Rational}
    (same : first = last) (inFirst : patch.Contains first) (inLast : patch.Contains last) (depth : Nat)
    (axis : Fin 3) : patch.liftAt first inFirst depth axis = patch.liftAt last inLast depth axis := by
  cases same
  rfl

/-- The sum of the original axis secant magnitudes on this retained graph box. -/
public def secantMagnitudeSum (patch : Patch equation box normal) : Rational :=
  let magnitude (axis : Fin 3) := (patch.tests.secants axis).range.magnitude
  magnitude 0 + magnitude 1 + magnitude 2

/-- The original axis magnitudes have nonnegative sum. -/
public theorem secantMagnitudeSum_nonneg (patch : Patch equation box normal) : 0 ≤ patch.secantMagnitudeSum := by
  have nonnegative (axis : Fin 3) := (patch.tests.secants axis).range.magnitude_nonneg
  have sum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (nonnegative 0) (nonnegative 1))
    (nonnegative 2)
  rw [add_zero, add_zero] at sum
  exact sum

/-- The Cartesian movement allowance of two finite original lifts uses the transverse gap and both widths. -/
public def variationAllowance (patch : Patch equation box normal) (gap : Rational)
    (firstDepth lastDepth : Nat) : Rational :=
  let width := (box.axis normal).width
  let first := (1 / 2 : Rational) ^ firstDepth * width
  let last := (1 / 2 : Rational) ^ lastDepth * width
  gap + last + ((patch.tests.secants normal).range.magnitude * first + gap * patch.secantMagnitudeSum) /
    patch.orientation.margin

/-- The displayed variation allowance is the exact rational formula for the same two finite depths. -/
public theorem variationAllowance_eq (patch : Patch equation box normal) (gap : Rational)
    (firstDepth lastDepth : Nat) :
    patch.variationAllowance gap firstDepth lastDepth =
      gap + ((1 / 2 : Rational) ^ lastDepth * (box.axis normal).width) +
        ((patch.tests.secants normal).range.magnitude * ((1 / 2 : Rational) ^ firstDepth * (box.axis normal).width) +
          gap * patch.secantMagnitudeSum) / patch.orientation.margin :=
  (rfl)

/-- Two finite lifts in the same chart move by their transverse gap and the retained clock allowances.

Transport the first clock above the second original tag without changing
its height. The stored secants pay this transverse change in the original
equation. Its residual and the target normal margin then pay the second
finite clock. The original equation and both original tags are retained.
-/
public theorem liftAt_variation_le (patch : Patch equation box normal) (first last : Point Rational)
    (inFirst : patch.Contains first) (inLast : patch.Contains last) (firstDepth lastDepth : Nat)
    {gap : Rational} (nonnegative : 0 ≤ gap)
    (horizontal : ratAbs (last.x - first.x) ≤ gap) (vertical : ratAbs (last.y - first.y) ≤ gap)
    (axis : Fin 3) :
    ratAbs (patch.liftAt last inLast lastDepth axis - patch.liftAt first inFirst firstDepth axis) ≤
      patch.variationAllowance gap firstDepth lastDepth := by
  let axes := graphAxes normal
  let p := patch.liftAt first inFirst firstDepth
  let q := (patch.fiber last inLast).point (p normal)
  let r := patch.liftAt last inLast lastDepth
  let range := (patch.tests.secants normal).range
  let width := (box.axis normal).width
  let cost := range.magnitude * ((1 / 2 : Rational) ^ firstDepth * width) + gap * patch.secantMagnitudeSum
  have pInside := patch.liftAt_inside first inFirst firstDepth
  have qInside : box.Contains q := (patch.fiber last inLast).point_inside (pInside normal)
  have qNormal : q normal = p normal := (patch.fiber last inLast).point_direction _
  have qHorizontal : q axes.t = last.x := by
    change (patch.fiber last inLast).point (p normal) axes.t = last.x
    rw [(patch.fiber last inLast).point_transverse _ _ (graphAxes_distinct normal).2.1]
    exact ite_eq_left rfl
  have qVertical : q axes.r = last.y := by
    change (patch.fiber last inLast).point (p normal) axes.r = last.y
    rw [(patch.fiber last inLast).point_transverse _ _ (graphAxes_distinct normal).2.2]
    exact ite_eq_right (Ne.symm (graphAxes_distinct normal).1)
  have qProject : patch.project q = last := by
    change (⟨q axes.t, q axes.r⟩ : Point Rational) = last
    rw [qHorizontal, qVertical]
  have pProject : patch.project p = first := patch.liftAt_project first inFirst firstDepth
  have coordinateGap (coordinate : Fin 3) : ratAbs (q coordinate - p coordinate) ≤ gap := by
    rcases graphAxes_complete normal coordinate with ht | hr | hn
    · subst coordinate
      have exactP : p axes.t = first.x := congrArg Point.x pProject
      rw [qHorizontal, exactP]
      exact horizontal
    · subst coordinate
      have exactP : p axes.r = first.y := congrArg Point.y pProject
      rw [qVertical, exactP]
      exact vertical
    · subst coordinate
      rw [qNormal, sub_self, show ratAbs (0 : Rational) = 0 by decide +kernel]
      exact nonnegative
  have originalGap := patch.tests.secants.abs_eval_sub_le pInside qInside
  let magnitude (coordinate : Fin 3) := (patch.tests.secants coordinate).range.magnitude
  have budgetAt (coordinate : Fin 3) :
      ratAbs (q coordinate - p coordinate) * magnitude coordinate ≤ gap * magnitude coordinate :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (coordinateGap coordinate)
      ((patch.tests.secants coordinate).range.magnitude_nonneg)
  have equationGap : ratAbs (equation.eval q - equation.eval p) ≤ gap * patch.secantMagnitudeSum :=
    (originalGap.trans (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (budgetAt 0) (budgetAt 1)) (budgetAt 2))).trans_eq (by
        unfold secantMagnitudeSum
        dsimp only [magnitude]
        ring1)
  have firstResidual := patch.liftAt_residual first inFirst firstDepth
  rw [patch.selectedBracket_width first inFirst firstDepth] at firstResidual
  have residual : ratAbs (equation.eval q) ≤ cost := by
    have add := (abs_add_le_direct (equation.eval p) (equation.eval q - equation.eval p)).trans
      (Arithmetic.add_le_add_direct firstResidual equationGap)
    rw [show equation.eval p + (equation.eval q - equation.eval p) = equation.eval q by ring1] at add
    exact add
  have positive := patch.orientation.margin_pos
  have residualNonnegative := (Arithmetic.abs_nonneg_direct _).trans residual
  have lastWidthNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) lastDepth)
    (box.axis normal).width_nonneg
  have nonnegativeAllowance : 0 ≤ (1 / 2 : Rational) ^ lastDepth * width + cost / patch.orientation.margin :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct lastWidthNonnegative (Field.div_nonneg_direct residualNonnegative positive.le))
  have sameLift : patch.liftAt (patch.project q) (patch.project_inside qInside) lastDepth axis = r axis :=
    patch.liftAt_eq_of_tag_eq qProject (patch.project_inside qInside) inLast lastDepth axis
  have read := patch.liftAtAllowance_covers qInside residual lastDepth axis
  rw [sameLift, patch.liftAtAllowance_eq] at read
  have normalPay : ratAbs (r axis - q axis) ≤
      (1 / 2 : Rational) ^ lastDepth * width + cost / patch.orientation.margin := by
    by_cases selected : axis = normal
    · rw [ite_eq_left selected] at read
      exact read
    · rw [ite_eq_right selected] at read
      exact read.trans nonnegativeAllowance
  change ratAbs (r axis - p axis) ≤ _
  rw [show r axis - p axis = (r axis - q axis) + (q axis - p axis) by ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct normalPay (coordinateGap axis))).trans_eq (by
    rw [patch.variationAllowance_eq]
    dsimp only [width, cost, range]
    ring1)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
