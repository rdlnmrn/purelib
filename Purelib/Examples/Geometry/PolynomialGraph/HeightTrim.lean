module

public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Chart
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Tactic.Ring

/-! # Finite brackets of the height trim of a polynomial graph -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment environment_zero environment_one)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.LinearAlgebra.Coordinates3 (Vector)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original sparse height of the graph `z = x²(1+y)`. -/
@[expose] public def height : Sparse Rational 2 :=
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  (x.mul x).mul ((Sparse.constant 1).add y)

/-- Read the original height on the horizontal fiber at the displayed ordinate. -/
@[expose] public def fiber (y x : Rational) : Rational := x * x * (1 + y)

/-- The retained original polynomial evaluates to the exact scalar fiber map. -/
public theorem height_eval (point : Point Rational) : height.eval point.environment = fiber point.y point.x := by
  unfold height
  rw [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_atom, environment_zero, environment_one]
  rfl

/-- The original bottom boundary level cannot occur at a rational horizontal coordinate. -/
public theorem no_bottom_meet (x : Rational) : fiber 0 x ≠ 1 / 2 := by
  intro meet
  have square : x * x = 1 / 2 := (show x * x = fiber 0 x by unfold fiber; ring1).trans meet
  exact (Fraction.Square.inspect (1 / 2 : Rational)).not_square_of_missing (by decide +kernel) x square

/-- Both original parameter axes have the same unit interval. -/
@[expose] public def unit : Bounds := ⟨0, 1, by decide +kernel⟩

/-- All horizontal level meets are bracketed inside the upper half of the original x interval. -/
@[expose] public def crossingSpan : Bounds := ⟨1 / 2, 1, by decide +kernel⟩

/-- The original ambient graph cut by the literal height inequality, over the unit square. -/
@[expose] public def Trimmed (physical : Vector Rational) : Prop :=
  PolynomialTrimmed height 2 (fun point => Box.unit.Contains ⟨point.x, point.y⟩) physical ∧ physical.s ≤ 1 / 2

/-- The exact original graph chart reads the ambient trim as its original fiber inequality. -/
public theorem trimmed_position (point : Point Rational) :
    Trimmed (polynomialPosition height 2 point) ↔
      Box.unit.Contains ⟨point.x, point.y⟩ ∧ fiber point.y point.x ≤ 1 / 2 := by
  have projection := polynomialCoordinates_position height 2 point
  unfold Trimmed PolynomialTrimmed
  rw [projection]
  have original : (polynomialPosition height 2 point).s = height.eval point.environment := rfl
  rw [original, height_eval]
  exact ⟨fun inside => ⟨inside.1.2, inside.2⟩,
    fun inside => ⟨⟨polynomialPosition_zero height 2 point, inside.1⟩, inside.2⟩⟩

/-- Height is increasing with the ordinate for every fixed horizontal coordinate. -/
public theorem fiber_le_of_y_le (x : Rational) {y z : Rational} (ordered : y ≤ z) :
    fiber y x ≤ fiber z x := by
  have sq : 0 ≤ x * x := (Arithmetic.sq_nonneg_direct x).trans_eq (by ring1)
  have shift : 1 + y ≤ 1 + z :=
    (show (1 : Rational) + y = y + 1 by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct ordered 1).trans_eq (by ring1))
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct shift sq

/-- The original height increases strictly along every nonnegative horizontal fiber. -/
public theorem fiber_lt_of_x_lt {y x z : Rational} (yNonneg : 0 ≤ y)
    (xNonneg : 0 ≤ x) (ordered : x < z) : fiber y x < fiber y z := by
  have zPositive := xNonneg.trans_lt ordered
  have sumPositive := Arithmetic.add_pos_of_nonneg_of_pos_direct xNonneg zPositive
  have yFactor := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (show (0 : Rational) < 1 by decide +kernel) yNonneg
  have difference : 0 < (z - x) * (x + z) * (1 + y) :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) sumPositive) yFactor
  apply Arithmetic.lt_of_sub_pos_direct
  exact difference.trans_eq (by unfold fiber; ring1)

/-- Weak horizontal order preserves the original height inequality. -/
public theorem fiber_le_of_x_le {y x z : Rational} (yNonneg : 0 ≤ y)
    (xNonneg : 0 ≤ x) (ordered : x ≤ z) : fiber y x ≤ fiber y z := by
  by_cases equal : x = z
  · rw [equal]
  · exact (fiber_lt_of_x_lt yNonneg xNonneg
      ⟨ordered, fun reverse => equal (Basic.le_antisymm x z ordered reverse)⟩).le

/-- The original [1/2,1] bracket follows directly from the endpoint signs on the unit ordinate interval. -/
@[expose] public def initial (y : Rational) (inside : unit.Contains y) : Bracket (fiber y) (1 / 2) :=
  Bracket.ofInterval (fiber y) (1 / 2) crossingSpan
    ((fiber_le_of_y_le (1 / 2) inside.2).trans_eq (by decide +kernel))
    ((show (1 / 2 : Rational) ≤ fiber 0 1 by decide +kernel).trans (fiber_le_of_y_le 1 inside.1))

/-- Refine the original sign bracket using its cached rational midpoint bisections. -/
@[expose] public def bracket (y : Rational) (inside : unit.Contains y) (depth : Nat) : Bracket (fiber y) (1 / 2) :=
  Bracket.latest ((initial y inside).refine depth)

/-- No retained endpoint leaves the original horizontal [1/2,1] interval. -/
public theorem bracket_refines (y : Rational) (inside : unit.Contains y) (depth : Nat) :
    (bracket y inside depth).interval.Refines crossingSpan :=
  (initial y inside).refine_latest_refines depth

/-- The exact retained width is the original half-unit width halved at each step. -/
public theorem bracket_width (y : Rational) (inside : unit.Contains y) (depth : Nat) :
    (bracket y inside depth).interval.width = (1 / 2 : Rational) ^ depth * (1 / 2) := by
  induction depth with
  | zero =>
    unfold bracket
    rw [Bracket.refine_latest_zero]
    change crossingSpan.width = _
    decide +kernel
  | succ depth previous =>
    unfold bracket at previous ⊢
    rw [Bracket.refine_latest_succ, Bracket.bisect_width, previous, pow_succ]
    ring1

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
