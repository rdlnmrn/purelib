module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Enclosure
import Purelib.NumberTheory.SquareClass.Rational.Nonsquare
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The nonrational join of a decreasing line and an increasing parabola -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane.Point (environment environment_zero)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The common horizontal unit interval of the two original graphs. -/
@[expose] public def extent : Bounds := ⟨0, 1, by decide +kernel⟩

/-- The first original rational graph decreases from three quarters to one quarter. -/
@[expose] public def line : RationalFunction 2 :=
  .sub (.constant (3 / 4)) (.mul (.constant (1 / 2)) (.coordinate 0))

/-- The second original rational graph increases from one quarter to three quarters. -/
@[expose] public def parabola : RationalFunction 2 :=
  .add (.constant (1 / 4)) (.mul (.constant (1 / 2)) ((.coordinate 0 : RationalFunction 2).pow 2))

/-- Read the first original graph at its actual horizontal coordinate. -/
public theorem line_ordinate (x : Rational) : ordinate line x = 3 / 4 - (1 / 2) * x := by
  let env := environment (⟨x, 0⟩ : Purelib.Geometry.Plane.Point Rational)
  have coordinate : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  change line.eval env = _
  unfold line
  rw [RationalFunction.eval_sub _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) coordinate),
    RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_constant,
    RationalFunction.eval_coordinate]
  rfl

/-- Read the second original graph at its actual horizontal coordinate. -/
public theorem parabola_ordinate (x : Rational) : ordinate parabola x = 1 / 4 + (1 / 2) * x ^ 2 := by
  let env := environment (⟨x, 0⟩ : Purelib.Geometry.Plane.Point Rational)
  have coordinate : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  change parabola.eval env = _
  unfold parabola
  rw [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_pow _ _ coordinate 2)), RationalFunction.eval_mul,
    RationalFunction.eval_constant, RationalFunction.eval_constant,
    RationalFunction.eval_pow, RationalFunction.eval_coordinate]
  rfl

/-- The actual roots of the two rational graphs would solve the same golden-section quadratic. -/
public theorem difference (x : Rational) : heightDifference line parabola x = (x ^ 2 + x - 1) * (1 / 2) := by
  rw [heightDifference, line_ordinate, parabola_ordinate]
  have constants : (1 / 4 : Rational) - 3 / 4 = -(1 / 2 : Rational) := by decide +kernel
  calc
    _ = ((1 / 4 : Rational) - 3 / 4) + (1 / 2) * (x ^ 2 + x) := by ring1
    _ = _ := by rw [constants]; ring1

/-- The retained sign bracket lies strictly inside the original unit extent. -/
@[expose] public def initial : Bounds := ⟨3 / 5, 5 / 8, by decide +kernel⟩

/-- The original endpoints certify opposite branches on the two sides of the isolated switch. -/
public theorem initial_signs :
    heightDifference line parabola initial.lower < 0 ∧ 0 < heightDifference line parabola initial.upper := by
  rw [difference, difference]
  decide +kernel

/-- The crossing branch order is determined by the strict increase of the original difference. -/
private theorem difference_increasing (x y : Rational) (first : extent.Contains x) (_ : extent.Contains y)
    (ordered : x < y) : heightDifference line parabola x < heightDifference line parabola y := by
  have square := Arithmetic.pow_le_pow_direct first.1 ordered.le 2
  have combined : x ^ 2 + x < y ^ 2 + y :=
    (Arithmetic.add_le_add_right_direct square x).trans_lt (Arithmetic.add_lt_add_left_direct ordered (y ^ 2))
  have shifted := Arithmetic.sub_lt_sub_right_direct combined 1
  rw [difference, difference]
  exact Arithmetic.mul_lt_mul_of_pos_right_direct shifted (by decide +kernel)

/-- The actual original line and parabola have an isolated, oriented upper-boundary crossing. -/
public def crossing : UpperCrossing extent line parabola :=
  ⟨Bracket.ofInterval _ _ initial initial_signs.1.le initial_signs.2.le, by decide +kernel, fun x _ => by
    let env := environment (⟨x, 0⟩ : Purelib.Geometry.Plane.Point Rational)
    have coordinate : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
    exact ⟨RationalFunction.defined_sub _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) coordinate),
      RationalFunction.defined_add _ _ _ (RationalFunction.defined_constant _ _)
        (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
          (RationalFunction.defined_pow _ _ coordinate 2))⟩, difference_increasing⟩

/-- The original line–parabola crossing retains its independently checked initial interval. -/
public theorem crossing_initial_interval : crossing.initial.interval = initial :=
  (rfl)

/-- There is no rational equal-height coordinate for these two original arcs. -/
public theorem noRationalJoin (x : Rational) : ordinate parabola x ≠ ordinate line x := by
  intro equal
  have zero : heightDifference line parabola x = 0 := by
    rw [heightDifference, equal]
    ring1
  rw [difference] at zero
  have equation : x ^ 2 + x = 1 := by
    have eliminate := congrArg (fun value : Rational => value * 2) zero
    have half : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
    have reduction : (x ^ 2 + x - 1) * (1 / 2) * 2 = x ^ 2 + x - 1 := by
      calc
        _ = (x ^ 2 + x - 1) * ((1 / 2 : Rational) * 2) := by ring1
        _ = _ := by rw [half]; ring1
    rw [reduction] at eliminate
    exact (show x ^ 2 + x = (x ^ 2 + x - 1) + 1 by ring1).trans
      ((congrArg (fun value : Rational => value + 1) eliminate).trans (by decide +kernel))
  apply Purelib.NumberTheory.SquareClass.Rational.Nonsquare.square_ne_five (2 * x + 1)
  calc
    _ = 4 * (x ^ 2 + x) + 1 := by ring1
    _ = _ := by rw [equation]; decide +kernel

/-- The actual shrinking bracket has its original dyadic width times one fortieth. -/
public theorem bracket_width (depth : Nat) :
    (crossing.bracket depth).interval.width = (1 / 2 : Rational) ^ depth * (1 / 40) := by
  rw [crossing.bracket_width]
  have exactWidth : crossing.initial.interval.width = (1 / 40 : Rational) := by
    unfold crossing
    decide +kernel
  rw [exactWidth]

/-- The two original arcs share the unit ordinate modulus despite their opposite monotonicity. -/
public def ordinateModulus : UpperCrossing.OrdinateModulus extent line parabola := by
  refine ⟨1, by decide +kernel, ?_, ?_⟩
  · intro x y _ _ ordered
    rw [line_ordinate, line_ordinate]
    have gap : 0 ≤ y - x := Arithmetic.sub_nonneg_direct ordered
    have small := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (1 / 2 : Rational) ≤ 1) gap
    have positive := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) gap
    have original : (3 / 4 : Rational) - (1 / 2) * y - (3 / 4 - (1 / 2) * x) = -(1 / 2 * (y - x)) := by
      ring1
    rw [original]
    have zero : -(0 : Rational) = 0 := by decide +kernel
    have radius := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) gap
    exact ⟨Arithmetic.neg_le_neg_direct small, ((Arithmetic.neg_le_neg_direct positive).trans_eq zero).trans radius⟩
  · intro x y first last ordered
    rw [parabola_ordinate, parabola_ordinate]
    have gap : 0 ≤ y - x := Arithmetic.sub_nonneg_direct ordered
    have factor : 0 ≤ y + x := (by decide +kernel : (0 : Rational) = 0 + 0).trans_le
      (Arithmetic.add_le_add_direct last.1 first.1)
    have factorUpper : (1 / 2 : Rational) * (y + x) ≤ 1 := by
      have added := Arithmetic.add_le_add_direct last.2 first.2
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct added (by decide +kernel)).trans_eq (by decide +kernel)
    have original : (1 / 4 : Rational) + 1 / 2 * y ^ 2 - (1 / 4 + 1 / 2 * x ^ 2) =
        (1 / 2 * (y + x)) * (y - x) := by ring1
    rw [original]
    have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
    have left := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct half factor) gap
    have radius := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) gap
    have zero : -(0 : Rational) = 0 := by decide +kernel
    exact ⟨((Arithmetic.neg_le_neg_direct radius).trans_eq zero).trans left,
      Arithmetic.mul_le_mul_of_nonneg_right_direct factorUpper gap⟩

/-- Both original graphs remain strictly above the base and below the top wall throughout the extent. -/
public theorem original_heights (x : Rational) (inside : extent.Contains x) :
    (1 / 4 ≤ ordinate line x ∧ ordinate line x ≤ 3 / 4) ∧
      (1 / 4 ≤ ordinate parabola x ∧ ordinate parabola x ≤ 3 / 4) := by
  rw [line_ordinate, parabola_ordinate]
  have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have firstLow := Arithmetic.mul_nonneg_direct half inside.1
  have firstHigh := Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 half
  have lastLow := Arithmetic.mul_nonneg_direct half (Arithmetic.sq_nonneg_direct x)
  have square := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq
    (by decide +kernel : (1 : Rational) ^ 2 = 1)
  have lastHigh := Arithmetic.mul_le_mul_of_nonneg_left_direct square half
  exact ⟨⟨(by decide +kernel : (1 / 4 : Rational) = 3 / 4 - 1 / 2 * 1).trans_le
      (Arithmetic.sub_le_sub_left_direct firstHigh _),
    (Arithmetic.sub_le_sub_left_direct firstLow _).trans_eq (by decide +kernel)⟩,
    ⟨(by decide +kernel : (1 / 4 : Rational) = 1 / 4 + 0).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) lastLow),
      (Arithmetic.add_le_add_direct (Basic.le_refl _) lastHigh).trans_eq (by decide +kernel)⟩⟩

/-- The retained original ordinate modulus uses ceiling one. -/
public theorem ordinateModulus_ceiling : ordinateModulus.ceiling = 1 := by
  unfold ordinateModulus
  rfl

end Purelib.Examples.Geometry.GraphStrip.LineParabola
