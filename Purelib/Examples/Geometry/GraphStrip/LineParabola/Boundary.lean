module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The actual directed tangent data of the line–parabola crossing -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The actual first quotient derivative of the original decreasing line. -/
public theorem line_slope (x : Rational) : slope line x = -(1 / 2 : Rational) := by
  let env := environment (⟨x, 0⟩ : Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have half := RationalFunction.defined_constant env (1 / 2)
  unfold slope line
  rw [RationalFunction.derivative_eval_sub _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ half coord),
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_mul _ _ _ _ half coord,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_coordinate, ite_eq_left rfl,
    RationalFunction.eval_constant]
  ring1

/-- The actual first quotient derivative of the original increasing parabola. -/
public theorem parabola_slope (x : Rational) : slope parabola x = x := by
  let env := environment (⟨x, 0⟩ : Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have square := RationalFunction.defined_pow env _ coord 2
  have half := RationalFunction.defined_constant env (1 / 2)
  unfold slope parabola
  rw [RationalFunction.derivative_eval_add _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ half square),
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_mul _ _ _ _ half square,
    RationalFunction.derivative_eval_constant, RationalFunction.eval_constant,
    RationalFunction.derivative_eval_pow _ _ _ coord, RationalFunction.derivative_eval_coordinate, ite_eq_left rfl,
    RationalFunction.eval_coordinate, show ((2 : Nat) : Rational) = 2 by decide +kernel,
    show 2 - 1 = 1 by decide +kernel]
  have read : env 0 = x := rfl
  change 0 + (0 * ((RationalFunction.coordinate 0).pow 2).eval env + 1 / 2 * (2 * env 0 ^ 1 * 1)) = x
  rw [read]
  have halfTwo : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
  calc
    _ = (1 / 2 * 2) * x := by ring1
    _ = x := by rw [halfTwo, Fraction.Field.one_mul]

/-- The original affine line has exactly zero second quotient derivative. -/
public theorem line_second (x : Rational) :
    ((line.derivative 0).derivative 0).eval (environment ⟨x, 0⟩) = 0 := by
  let env := environment (⟨x, 0⟩ : Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have half := RationalFunction.defined_constant env (1 / 2)
  unfold line
  rw [RationalFunction.derivative_eval_second_sub _ _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ half coord),
    RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_second_mul _ _ _ _ _ half coord,
    RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_constant]
  ring1

/-- The original parabola has its exact constant second quotient derivative. -/
public theorem parabola_second (x : Rational) :
    ((parabola.derivative 0).derivative 0).eval (environment ⟨x, 0⟩) = 1 := by
  let env := environment (⟨x, 0⟩ : Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have square := RationalFunction.defined_pow env _ coord 2
  have half := RationalFunction.defined_constant env (1 / 2)
  unfold parabola
  rw [RationalFunction.derivative_eval_second_add _ _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ half square),
    RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_second_mul _ _ _ _ _ half square,
    RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant, RationalFunction.derivative_eval_second_pow _ _ _ _ coord,
    RationalFunction.derivative_eval_coordinate, ite_eq_left rfl, RationalFunction.derivative_eval_second_coordinate,
    show ((2 : Nat) : Rational) = 2 by decide +kernel, show ((1 : Nat) : Rational) = 1 by decide +kernel,
    show 2 - 1 = 1 by decide +kernel, show 2 - 2 = 0 by decide +kernel, pow_zero]
  calc
    _ = (1 / 2 : Rational) * 2 := by ring1
    _ = 1 := by decide +kernel

/-- The same original slopes have size and variation bounded by one. -/
public def slopeModulus : SlopeModulus extent line parabola where
  ceiling := 1
  rate := 1
  ceiling_nonnegative := by decide +kernel
  rate_nonnegative := by decide +kernel
  bounded := by
    intro x inside
    rw [line_slope, parabola_slope, abs_of_nonnegative inside.1]
    exact ⟨by decide +kernel, inside.2⟩
  variation := by
    intro x y _ _
    rw [line_slope, line_slope, parabola_slope, parabola_slope, Fraction.Field.one_mul]
    exact ⟨(show Fraction.abs (-(1 / 2 : Rational) - -(1 / 2)) = 0 by decide +kernel).trans_le
      (Arithmetic.abs_nonneg_direct _), Basic.le_refl _⟩

/-- The retained original slope magnitude ceiling is one. -/
public theorem slopeModulus_ceiling : slopeModulus.ceiling = 1 := by
  unfold slopeModulus
  rfl

/-- The retained original slope variation coefficient is one. -/
public theorem slopeModulus_rate : slopeModulus.rate = 1 := by
  unfold slopeModulus
  rfl

/-- The decreasing line and increasing parabola meet transversely throughout their original bracket. -/
public theorem transverse : Transverse crossing where
  gap := by
    intro x inside
    have entire := crossing.bracket_inside 0
    have contained : extent.Contains x := by
      rw [crossing.bracket_zero] at entire
      exact ⟨entire.1.trans inside.1, inside.2.trans entire.2⟩
    rw [line_slope, parabola_slope]
    exact (by decide +kernel : (-(1 / 2) : Rational) < 0).trans_le contained.1

/-- The original first chart keeps the actual line above the original base until the candidate. -/
@[expose] public def leftStrip (candidate : Cut crossing) : GraphStrip :=
  ⟨⟨0, candidate.marker, candidate.marker_inside.1⟩, .constant 0, line⟩

/-- The original second chart keeps the actual parabola after the candidate. -/
@[expose] public def rightStrip (candidate : Cut crossing) : GraphStrip :=
  ⟨⟨candidate.marker, 1, candidate.marker_inside.2⟩, .constant 0, parabola⟩

/-- Both independently chosen original chart restrictions remain regular graph strips. -/
public theorem strips_regular (candidate : Cut crossing) :
    (leftStrip candidate).Regular ∧ (rightStrip candidate).Regular := by
  have left {x : Rational} (inside : (leftStrip candidate).horizontal.Contains x) : extent.Contains x :=
    ⟨inside.1, inside.2.trans candidate.marker_inside.2⟩
  have right {x : Rational} (inside : (rightStrip candidate).horizontal.Contains x) : extent.Contains x :=
    ⟨candidate.marker_inside.1.trans inside.1, inside.2⟩
  have lower (x : Rational) : ordinate (.constant 0) x = 0 := RationalFunction.eval_constant _ _
  refine ⟨⟨fun _ _ => RationalFunction.defined_constant _ _, fun x inside => (crossing.defined x (left inside)).1,
    fun x inside => ?_⟩,
    ⟨fun _ _ => RationalFunction.defined_constant _ _, fun x inside => (crossing.defined x (right inside)).2,
      fun x inside => ?_⟩⟩
  · change ordinate (.constant 0) x < ordinate line x
    rw [lower]
    exact (by decide +kernel : (0 : Rational) < 1 / 4).trans_le (original_heights x (left inside)).1.1
  · change ordinate (.constant 0) x < ordinate parabola x
    rw [lower]
    exact (by decide +kernel : (0 : Rational) < 1 / 4).trans_le (original_heights x (right inside)).2.1

/-- The retained area mask reads these actual chart restrictions with an exact seam convention.

The rational candidate may have unequal heights. The left chart owns the
candidate's vertical line, and the right chart owns tags strictly after it.
The real original enclosure pays any resulting membership discrepancy.
-/
public theorem cut_contains_strips (candidate : Cut crossing) (point : Canonical) :
    candidate.Contains Box.unit point ↔
      ((leftStrip candidate).Contains ⟨point.re, point.im⟩ ∨
        (candidate.marker < point.re ∧ (rightStrip candidate).Contains ⟨point.re, point.im⟩)) := by
  have lower (x : Rational) : ordinate (.constant 0) x = 0 := RationalFunction.eval_constant _ _
  change (Box.unit.Contains point ∧ point.im ≤ switched line parabola candidate.marker point.re) ↔
    ((0 ≤ point.re ∧ point.re ≤ candidate.marker) ∧ ordinate (.constant 0) point.re ≤ point.im ∧
      point.im ≤ ordinate line point.re) ∨
    (candidate.marker < point.re ∧ (candidate.marker ≤ point.re ∧ point.re ≤ 1) ∧
      ordinate (.constant 0) point.re ≤ point.im ∧ point.im ≤ ordinate parabola point.re)
  rw [lower]
  unfold switched
  by_cases left : point.re ≤ candidate.marker
  · rw [ite_eq_left left]
    refine ⟨fun inside => Or.inl ⟨⟨inside.1.1, left⟩, inside.1.2.2.1, inside.2⟩, ?_⟩
    rintro (inside | after)
    · have horizontal : extent.Contains point.re := ⟨inside.1.1, inside.1.2.trans candidate.marker_inside.2⟩
      have upper := (original_heights point.re horizontal).1.2.trans (by decide +kernel : (3 / 4 : Rational) ≤ 1)
      exact ⟨⟨horizontal.1, horizontal.2, inside.2.1, inside.2.2.trans upper⟩, inside.2.2⟩
    · exact False.elim (after.1.2 left)
  · have after := Arithmetic.lt_of_not_ge_direct left
    rw [ite_eq_right left]
    refine ⟨fun inside => Or.inr ⟨after, ⟨after.le, inside.1.2.1⟩, inside.1.2.2.1, inside.2⟩, ?_⟩
    rintro (inside | inside)
    · exact False.elim (left inside.1.2)
    · have horizontal : extent.Contains point.re :=
        ⟨candidate.marker_inside.1.trans inside.2.1.1, inside.2.1.2⟩
      have upper := (original_heights point.re horizontal).2.2.trans (by decide +kernel : (3 / 4 : Rational) ≤ 1)
      exact ⟨⟨horizontal.1, horizontal.2, inside.2.2.1, inside.2.2.2.trans upper⟩, inside.2.2.2⟩

end Purelib.Examples.Geometry.GraphStrip.LineParabola
