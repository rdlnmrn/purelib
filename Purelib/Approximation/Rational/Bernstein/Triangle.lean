module

public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Coordinates3.Vector
public import Purelib.Polynomial.Multivariate.Rational.Partial
public import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-!
# Quadratic triangular Bernstein polynomials

The vertices and the three cyclic side controls give a polynomial map on
the standard rational triangle with coordinates `(x,y)` and barycentric
weights `1-x-y, x, y`.
-/

namespace Purelib.Approximation.Rational.Bernstein.Triangle

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_le_mul_of_nonneg_left_direct
  mul_nonneg_direct sub_nonneg_direct)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Surface.Triangulation (Corner)

set_option genInjectivity false in
/-- Quadratic Bernstein controls for a map from a triangle to rational three-space. -/
public structure Quadratic where
  /-- The control at each original cyclic vertex. -/
  vertices : VectorData (Vector3 Rational) 3
  /-- The remaining control on the directed side starting at each cyclic vertex. -/
  sides : VectorData (Vector3 Rational) 3

/-- The six scalar terms of the quadratic triangular Bernstein basis. -/
private def blend {A : Type} (add mul : A → A → A) (two : A)
    (vertex side : Fin 3 → A) (u v w : A) : A :=
  add (add (add (mul (mul u u) (vertex 0)) (mul (mul v v) (vertex 1)))
      (mul (mul w w) (vertex 2)))
    (add (add (mul (mul (mul two u) v) (side 0)) (mul (mul (mul two v) w) (side 1)))
      (mul (mul (mul two w) u) (side 2)))

namespace Quadratic

/-- Read one rational coordinate of the Bernstein map at a standard triangle point. -/
public def component (controls : Quadratic) (read : Vector3 Rational → Rational)
    (point : Fin 2 → Rational) : Rational :=
  blend (· + ·) (· * ·) 2 (fun index => read (controls.vertices.get index))
    (fun index => read (controls.sides.get index)) (1 - point 0 - point 1) (point 0) (point 1)

/-- The exact position of the Bernstein map at a standard triangle point. -/
public def position (controls : Quadratic) (point : Fin 2 → Rational) : Vector3 Rational :=
  ⟨controls.component Vector3.t point, controls.component Vector3.r point, controls.component Vector3.s point⟩

/-- Produce an actual sparse bivariate polynomial from a scalar control coordinate. -/
public def coordinate (controls : Quadratic) (read : Vector3 Rational → Rational) : Sparse Rational 2 :=
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  blend Sparse.add Sparse.mul (Sparse.constant 2) (fun index => Sparse.constant (read (controls.vertices.get index)))
    (fun index => Sparse.constant (read (controls.sides.get index))) ((Sparse.constant 1).sub x |>.sub y) x y

/-- Evaluating the produced polynomial gives the original Bernstein component. -/
public theorem coordinate_eval (controls : Quadratic) (read : Vector3 Rational → Rational)
    (point : Fin 2 → Rational) :
    (controls.coordinate read).eval point = controls.component read point := by
  dsimp only [coordinate, component, blend]
  repeat first
    | rewrite [Sparse.eval_add]
    | rewrite [Sparse.eval_mul]
    | rewrite [Sparse.eval_sub]
    | rewrite [Sparse.eval_constant]
    | rewrite [Sparse.eval_atom]
  rfl

/-- A coordinate of the Bernstein map stays within the common control radius of a reference value.

The six coefficients in the barycentric Bernstein basis are nonnegative
on the closed standard triangle and sum to one.
-/
public theorem component_gap_le (controls : Quadratic) (read : Vector3 Rational → Rational)
    (point : Fin 2 → Rational) (xNonnegative : 0 ≤ point 0) (yNonnegative : 0 ≤ point 1)
    (inside : point 0 + point 1 ≤ 1) (reference radius : Rational)
    (vertex : ∀ slot, ratAbs (read (controls.vertices.get slot) - reference) ≤ radius)
    (side : ∀ slot, ratAbs (read (controls.sides.get slot) - reference) ≤ radius) :
    ratAbs (controls.component read point - reference) ≤ radius := by
  let x := point 0
  let y := point 1
  let u := 1 - point 0 - point 1
  let vertices := fun slot => read (controls.vertices.get slot) - reference
  let sides := fun slot => read (controls.sides.get slot) - reference
  have uNonnegative : 0 ≤ u := by
    unfold u
    rw [show (1 : Rational) - point 0 - point 1 = 1 - (point 0 + point 1) by ring1]
    exact sub_nonneg_direct inside
  have gap : controls.component read point - reference = blend (· + ·) (· * ·) 2 vertices sides u x y := by
    dsimp only [component, blend, vertices, sides, u, x, y]
    ring1
  have weighted (weight value : Rational) (nonnegative : 0 ≤ weight) (paid : ratAbs value ≤ radius) :
      ratAbs (weight * value) ≤ weight * radius := by
    rw [abs_mul_direct, abs_of_nonnegative nonnegative]
    exact mul_le_mul_of_nonneg_left_direct paid nonnegative
  have combined {a b m n : Rational} (first : ratAbs a ≤ m) (last : ratAbs b ≤ n) :
      ratAbs (a + b) ≤ m + n :=
    (abs_add_le_direct a b).trans (add_le_add_direct first last)
  have cross (a b : Rational) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ 2 * a * b :=
    mul_nonneg_direct (mul_nonneg_direct (by decide +kernel) ha) hb
  have bound := combined
    (combined (combined (weighted (u * u) (vertices 0) (mul_nonneg_direct uNonnegative uNonnegative) (vertex 0))
      (weighted (x * x) (vertices 1) (mul_nonneg_direct xNonnegative xNonnegative) (vertex 1)))
      (weighted (y * y) (vertices 2) (mul_nonneg_direct yNonnegative yNonnegative) (vertex 2)))
    (combined (combined (weighted (2 * u * x) (sides 0) (cross u x uNonnegative xNonnegative) (side 0))
      (weighted (2 * x * y) (sides 1) (cross x y xNonnegative yNonnegative) (side 1)))
      (weighted (2 * y * u) (sides 2) (cross y u yNonnegative uNonnegative) (side 2)))
  rw [gap]
  refine bound.trans_eq ?_
  dsimp only [u, x, y]
  ring1

/-- Evaluating the three sparse coordinate polynomials gives the original Bernstein map. -/
public theorem position_eval (controls : Quadratic) (point : Fin 2 → Rational) :
    controls.position point =
      ⟨(controls.coordinate Vector3.t).eval point, (controls.coordinate Vector3.r).eval point,
        (controls.coordinate Vector3.s).eval point⟩ :=
  Vector3.ext (controls.coordinate_eval Vector3.t point).symm (controls.coordinate_eval Vector3.r point).symm
    (controls.coordinate_eval Vector3.s point).symm

/-- Evaluating a sparse coordinate partial gives the corresponding unit coordinate. -/
private theorem atom_derivative (point : Fin 2 → Rational) (index direction : Fin 2) :
    (Sparse.derivative direction (Sparse.atom index)).eval point = if index = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction point _).symm.trans
    (RationalFunction.derivative_eval_coordinate point index direction)

/-- The exact quadratic coordinate difference is its sparse derivative at the midpoint applied to the displacement.

The two displayed midpoint identities determine the original rational
parameter. The formula uses the actual sparse polynomial derivative in
each parameter direction and holds for all rational endpoints.
-/
public theorem coordinate_sub_eq_midpoint_derivative (controls : Quadratic)
    (read : Vector3 Rational → Rational) (first last middle : Fin 2 → Rational)
    (midX : 2 * middle 0 = first 0 + last 0) (midY : 2 * middle 1 = first 1 + last 1) :
    let polynomial := controls.coordinate read
    polynomial.eval last - polynomial.eval first =
      (last 0 - first 0) * (Sparse.derivative 0 polynomial).eval middle +
        (last 1 - first 1) * (Sparse.derivative 1 polynomial).eval middle := by
  have lastX : last 0 = 2 * middle 0 - first 0 := by rw [midX]; ring1
  have lastY : last 1 = 2 * middle 1 - first 1 := by rw [midY]; ring1
  have xx : (Sparse.derivative 0 (Sparse.atom 0)).eval middle = 1 := by
    rw [atom_derivative, ite_eq_left rfl]
  have xy : (Sparse.derivative 0 (Sparse.atom 1)).eval middle = 0 := by
    rw [atom_derivative, ite_eq_right (by decide +kernel)]
  have yx : (Sparse.derivative 1 (Sparse.atom 0)).eval middle = 0 := by
    rw [atom_derivative, ite_eq_right (by decide +kernel)]
  have yy : (Sparse.derivative 1 (Sparse.atom 1)).eval middle = 1 := by
    rw [atom_derivative, ite_eq_left rfl]
  dsimp only
  rw [controls.coordinate_eval, controls.coordinate_eval]
  dsimp only [component, coordinate, blend]
  repeat first
    | rewrite [Sparse.eval_partial_add]
    | rewrite [Sparse.eval_partial_mul]
    | rewrite [Sparse.eval_partial_sub]
    | rewrite [Sparse.eval_partial_constant]
    | rewrite [Sparse.eval_mul]
    | rewrite [Sparse.eval_sub]
    | rewrite [Sparse.eval_constant]
    | rewrite [Sparse.eval_atom]
    | rewrite [xx]
    | rewrite [xy]
    | rewrite [yx]
    | rewrite [yy]
  rw [lastX, lastY]
  ring1

end Quadratic

/-- The standard triangle point at a clock on the selected directed cyclic side. -/
@[expose] public def edgePoint (side : Fin 3) (clock : Rational) : Fin 2 → Rational :=
  Fin.cases
    (Fin.cases clock (fun _ => 0))
    (Fin.cases (Fin.cases (1 - clock) (fun _ => clock)) (fun _ => Fin.cases 0 (fun _ => 1 - clock)))
    side

/-- The two original standard parameter coordinates of an edge midpoint are the endpoint means. -/
public theorem edgePoint_midpoint (slot : Fin 3) (axis : Fin 2) :
    edgePoint slot (1 / 2) axis =
      (1 / 2) * (edgePoint slot 0 axis + edgePoint (Corner.nextPosition slot) 0 axis) := by
  have allSlots : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have allAxes : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases allSlots slot with h | h | h <;> subst slot <;>
    rcases allAxes axis with h | h <;> subst axis <;> decide +kernel

/-- The quadratic side position from its ordered endpoint and interior controls. -/
public def edgePosition (first middle last : Vector3 Rational) (clock : Rational) : Vector3 Rational :=
  ((first.scale ((1 - clock) * (1 - clock))).add (last.scale (clock * clock))).add
    (middle.scale (2 * (1 - clock) * clock))

/-- The middle Bernstein control for interpolation at the rational half clock. -/
public def midpointControl (first middle last : Vector3 Rational) : Vector3 Rational :=
  (middle.scale 2).add ((first.add last).scale (-(1 / 2)))

/-- Read the three exact scalar corrections used in the middle Bernstein control. -/
public theorem midpointControl_coordinates (first middle last : Vector3 Rational) :
    midpointControl first middle last =
      ⟨2 * middle.t + -(1 / 2) * (first.t + last.t), 2 * middle.r + -(1 / 2) * (first.r + last.r),
        2 * middle.s + -(1 / 2) * (first.s + last.s)⟩ := by
  unfold midpointControl
  rfl

/-- One corrected edge control stays within three times the common raw sample radius.

This bound uses the two original endpoints and midpoint in their actual
interpolating combination. It accounts for the two negative endpoint
coefficients.
-/
public theorem midpointControl_component_gap_le (first middle last reference radius : Rational)
    (firstGap : ratAbs (first - reference) ≤ radius) (middleGap : ratAbs (middle - reference) ≤ radius)
    (lastGap : ratAbs (last - reference) ≤ radius) :
    ratAbs (2 * middle + -(1 / 2) * (first + last) - reference) ≤ 3 * radius := by
  have halfAbs : ratAbs (-(1 / 2 : Rational)) = 1 / 2 := by decide +kernel
  have twice : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
  have delta : 2 * middle + -(1 / 2) * (first + last) - reference =
      2 * (middle - reference) + -(1 / 2) * ((first - reference) + (last - reference)) := by
    calc
      _ = 2 * (middle - reference) + -(1 / 2) * (first + last) + reference := by ring1
      _ = 2 * (middle - reference) + -(1 / 2) * (first + last) +
          (1 / 2) * (2 * reference) := by rw [← mul_assoc, twice, one_mul]
      _ = _ := by ring1
  have twoBound : ratAbs (2 * (middle - reference)) ≤ 2 * radius := by
    rw [abs_mul_direct, show ratAbs (2 : Rational) = 2 by decide +kernel]
    exact mul_le_mul_of_nonneg_left_direct middleGap (by decide +kernel)
  have halfBound : ratAbs (-(1 / 2) * ((first - reference) + (last - reference))) ≤ (1 / 2) * (radius + radius) := by
    rw [abs_mul_direct, halfAbs]
    exact mul_le_mul_of_nonneg_left_direct
      ((abs_add_le_direct _ _).trans (add_le_add_direct firstGap lastGap)) (by decide +kernel)
  rw [delta]
  refine (abs_add_le_direct _ _).trans ((add_le_add_direct twoBound halfBound).trans_eq ?_)
  rw [show radius + radius = 2 * radius by ring1, ← mul_assoc, twice, one_mul]
  ring1

/-- A corrected middle control is within three raw nodal radii of the affine middle value.

The predicted midpoint is the exact mean of the predicted endpoints.
The same correction applied to the three observed errors gives the
difference from that affine midpoint.
-/
public theorem midpointControl_affine_gap_le (first middle last firstValue lastValue radius : Rational)
    (firstGap : ratAbs (first - firstValue) ≤ radius)
    (middleGap : ratAbs (middle - (1 / 2) * (firstValue + lastValue)) ≤ radius)
    (lastGap : ratAbs (last - lastValue) ≤ radius) :
    ratAbs (2 * middle + -(1 / 2) * (first + last) - (1 / 2) * (firstValue + lastValue)) ≤ 3 * radius := by
  let expected := (1 / 2 : Rational) * (firstValue + lastValue)
  have removeZero (value : Rational) : value - 0 = value := by ring1
  have firstPaid : ratAbs (first - firstValue - 0) ≤ radius := by rw [removeZero]; exact firstGap
  have middlePaid : ratAbs (middle - expected - 0) ≤ radius := by rw [removeZero]; exact middleGap
  have lastPaid : ratAbs (last - lastValue - 0) ≤ radius := by rw [removeZero]; exact lastGap
  have result := midpointControl_component_gap_le (first - firstValue) (middle - expected) (last - lastValue)
    0 radius firstPaid middlePaid lastPaid
  rw [removeZero] at result
  refine (congrArg ratAbs ?_).le.trans result
  dsimp only [expected]
  ring1

/-- The interpolating middle control is invariant under reversing the endpoints. -/
public theorem midpointControl_reverse (first middle last : Vector3 Rational) :
    midpointControl first middle last = midpointControl last middle first := by
  apply Vector3.ext <;> dsimp only [midpointControl, Vector3.scale, Vector3.add] <;> ring1

/-- At the half clock the side polynomial reads the actual interpolated midpoint. -/
public theorem edgePosition_half (first middle last : Vector3 Rational) :
    edgePosition first (midpointControl first middle last) last (1 / 2) = middle := by
  have complement : (1 : Rational) - 1 / 2 = 1 / 2 := by decide +kernel
  have middleWeight : (2 : Rational) * (1 / 2) * (1 / 2) = 1 / 2 := by decide +kernel
  have twice : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
  have negate : (1 / 2 : Rational) * -(1 / 2) = -((1 / 2) * (1 / 2)) := by decide +kernel
  have component (a b c : Rational) :
      ((1 / 2) * (1 / 2)) * a + ((1 / 2) * (1 / 2)) * c +
        (1 / 2) * (2 * b + -(1 / 2) * (a + c)) = b := by
    rw [mul_add (1 / 2 : Rational) (2 * b), ← mul_assoc, twice, one_mul, ← mul_assoc, negate]
    ring1
  unfold edgePosition
  rw [complement, middleWeight]
  exact Vector3.ext (component first.t middle.t last.t) (component first.r middle.r last.r)
    (component first.s middle.s last.s)

/-- At the starting clock the side polynomial reads the first control. -/
public theorem edgePosition_zero (first middle last : Vector3 Rational) :
    edgePosition first middle last 0 = first := by
  apply Vector3.ext <;> dsimp only [edgePosition, Vector3.scale, Vector3.add] <;> ring1

/-- Reversing the endpoint order and the unit clock preserves the entire quadratic side. -/
public theorem edgePosition_reverse (first middle last : Vector3 Rational) (clock : Rational) :
    edgePosition first middle last clock = edgePosition last middle first (1 - clock) := by
  apply Vector3.ext <;> dsimp only [edgePosition, Vector3.scale, Vector3.add] <;> ring1

/-- At every rational clock, the triangular polynomial restricts to its three directed side controls.

Each side starts at the corner indexed by the side and finishes at its
cyclic successor. The coefficient of the opposite vertex vanishes.
-/
public theorem Quadratic.position_edge (controls : Quadratic) (side : Fin 3) (clock : Rational) :
    controls.position (edgePoint side clock) =
      edgePosition (controls.vertices.get side) (controls.sides.get side)
        (controls.vertices.get (Corner.nextPosition side)) clock := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have x0 : edgePoint 0 clock 0 = clock := rfl
  have y0 : edgePoint 0 clock 1 = 0 := rfl
  have x1 : edgePoint 1 clock 0 = 1 - clock := rfl
  have y1 : edgePoint 1 clock 1 = clock := rfl
  have x2 : edgePoint 2 clock 0 = 0 := rfl
  have y2 : edgePoint 2 clock 1 = 1 - clock := rfl
  have n0 : Corner.nextPosition 0 = 1 := by decide +kernel
  have n1 : Corner.nextPosition 1 = 2 := by decide +kernel
  have n2 : Corner.nextPosition 2 = 0 := by decide +kernel
  rcases all side with h | h | h <;> subst side
  all_goals
    apply Vector3.ext <;>
      dsimp only [position, component, blend, edgePosition, Vector3.scale, Vector3.add] <;>
      simp only [x0, y0, x1, y1, x2, y2, n0, n1, n2] <;> ring1

namespace Quadratic

/-- The actual sparse partial in the first standard coordinate reads the three degree-one control differences. -/
private theorem partial_zero (controls : Quadratic) (read : Vector3 Rational → Rational)
    (point : Fin 2 → Rational) :
    let v := fun slot => read (controls.vertices.get slot)
    let e := fun slot => read (controls.sides.get slot)
    (Sparse.derivative 0 (controls.coordinate read)).eval point =
      2 * ((1 - point 0 - point 1) * (e 0 - v 0) + point 0 * (v 1 - e 0) + point 1 * (e 1 - e 2)) := by
  have dx : (Sparse.derivative 0 (Sparse.atom 0)).eval point = 1 := by
    rw [atom_derivative, ite_eq_left rfl]
  have dy : (Sparse.derivative 0 (Sparse.atom 1)).eval point = 0 := by
    rw [atom_derivative, ite_eq_right (by decide +kernel)]
  dsimp only [coordinate, blend]
  repeat first
    | rewrite [Sparse.eval_partial_add]
    | rewrite [Sparse.eval_partial_mul]
    | rewrite [Sparse.eval_partial_sub]
    | rewrite [Sparse.eval_partial_constant]
    | rewrite [Sparse.eval_mul]
    | rewrite [Sparse.eval_sub]
    | rewrite [Sparse.eval_constant]
    | rewrite [Sparse.eval_atom]
    | rewrite [dx]
    | rewrite [dy]
  ring1

/-- The actual sparse partial in the second standard coordinate reads the three degree-one control differences. -/
private theorem partial_one (controls : Quadratic) (read : Vector3 Rational → Rational)
    (point : Fin 2 → Rational) :
    let v := fun slot => read (controls.vertices.get slot)
    let e := fun slot => read (controls.sides.get slot)
    (Sparse.derivative 1 (controls.coordinate read)).eval point =
      2 * ((1 - point 0 - point 1) * (e 2 - v 0) + point 0 * (e 1 - e 0) + point 1 * (v 2 - e 2)) := by
  have dx : (Sparse.derivative 1 (Sparse.atom 0)).eval point = 0 := by
    rw [atom_derivative, ite_eq_right (by decide +kernel)]
  have dy : (Sparse.derivative 1 (Sparse.atom 1)).eval point = 1 := by
    rw [atom_derivative, ite_eq_left rfl]
  dsimp only [coordinate, blend]
  repeat first
    | rewrite [Sparse.eval_partial_add]
    | rewrite [Sparse.eval_partial_mul]
    | rewrite [Sparse.eval_partial_sub]
    | rewrite [Sparse.eval_partial_constant]
    | rewrite [Sparse.eval_mul]
    | rewrite [Sparse.eval_sub]
    | rewrite [Sparse.eval_constant]
    | rewrite [Sparse.eval_atom]
    | rewrite [dx]
    | rewrite [dy]
  ring1

/-- Perturbing the six affine controls by a common radius changes either actual partial by at most four radii.

The quadratic derivative has three degree-one Bernstein weights. Each
control difference uses two of the original control errors. The affine
slope in the selected direction is the comparison value.
-/
public theorem coordinate_partial_gap_le (controls : Quadratic) (read : Vector3 Rational → Rational)
    (point : Fin 2 → Rational) (xNonnegative : 0 ≤ point 0) (yNonnegative : 0 ≤ point 1)
    (inside : point 0 + point 1 ≤ 1) (direction : Fin 2) (base xSlope ySlope radius : Rational)
    (vertices : ∀ slot, ratAbs (read (controls.vertices.get slot) -
      (base + xSlope * edgePoint slot 0 0 + ySlope * edgePoint slot 0 1)) ≤ radius)
    (sides : ∀ slot, ratAbs (read (controls.sides.get slot) -
      (base + xSlope * edgePoint slot (1 / 2) 0 + ySlope * edgePoint slot (1 / 2) 1)) ≤ radius) :
    ratAbs ((Sparse.derivative direction (controls.coordinate read)).eval point -
      (if direction = 0 then xSlope else ySlope)) ≤ 4 * radius := by
  let v := fun slot => read (controls.vertices.get slot)
  let e := fun slot => read (controls.sides.get slot)
  let u := 1 - point 0 - point 1
  let half : Rational := 1 / 2
  have h : 2 * half = 1 := by decide +kernel
  have uNonnegative : 0 ≤ u := by
    unfold u
    rw [show (1 : Rational) - point 0 - point 1 = 1 - (point 0 + point 1) by ring1]
    exact sub_nonneg_direct inside
  have v0 : ratAbs (v 0 - base) ≤ radius := by
    have result := vertices 0
    change ratAbs (v 0 - (base + xSlope * 0 + ySlope * 0)) ≤ radius at result
    rw [mul_zero, mul_zero, add_zero, add_zero] at result
    exact result
  have v1 : ratAbs (v 1 - (base + xSlope)) ≤ radius := by
    have result := vertices 1
    change ratAbs (v 1 - (base + xSlope * 1 + ySlope * 0)) ≤ radius at result
    rw [mul_one, mul_zero, add_zero] at result
    exact result
  have v2 : ratAbs (v 2 - (base + ySlope)) ≤ radius := by
    have result := vertices 2
    have readX : edgePoint 2 0 0 = 0 := by decide +kernel
    have readY : edgePoint 2 0 1 = 1 := by decide +kernel
    rw [readX, readY, mul_zero, mul_one, add_zero] at result
    exact result
  have e0 : ratAbs (e 0 - (base + xSlope * half)) ≤ radius := by
    have result := sides 0
    change ratAbs (e 0 - (base + xSlope * half + ySlope * 0)) ≤ radius at result
    rw [mul_zero, add_zero] at result
    exact result
  have e1 : ratAbs (e 1 - (base + xSlope * half + ySlope * half)) ≤ radius := by
    have result := sides 1
    have readX : edgePoint 1 (1 / 2) 0 = half := by decide +kernel
    have readY : edgePoint 1 (1 / 2) 1 = half := by decide +kernel
    rw [readX, readY] at result
    exact result
  have e2 : ratAbs (e 2 - (base + ySlope * half)) ≤ radius := by
    have result := sides 2
    have readX : edgePoint 2 (1 / 2) 0 = 0 := by decide +kernel
    have readY : edgePoint 2 (1 / 2) 1 = half := by decide +kernel
    rw [readX, readY, mul_zero, add_zero] at result
    exact result
  have difference {a b aa bb : Rational} (left : ratAbs (a - aa) ≤ radius)
      (right : ratAbs (b - bb) ≤ radius) :
      ratAbs ((a - b) - (aa - bb)) ≤ 2 * radius := by
    rw [show (a - b) - (aa - bb) = (a - aa) + -(b - bb) by ring1]
    exact (abs_add_le_direct _ _).trans ((add_le_add_direct left ((abs_neg_direct _).le.trans right)).trans_eq
      (by ring1))
  have upper (a b c slope : Rational)
      (first : ratAbs (a - slope * half) ≤ 2 * radius)
      (second : ratAbs (b - slope * half) ≤ 2 * radius)
      (third : ratAbs (c - slope * half) ≤ 2 * radius) :
      ratAbs (2 * (u * a + point 0 * b + point 1 * c) - slope) ≤ 4 * radius := by
    have split : 2 * (u * a + point 0 * b + point 1 * c) - slope =
        2 * (u * (a - slope * half) + point 0 * (b - slope * half) + point 1 * (c - slope * half)) := by
      calc
        _ = 2 * (u * a + point 0 * b + point 1 * c) - 2 * (half * slope) := by rw [← mul_assoc, h, one_mul]
        _ = _ := by dsimp only [u]; ring1
    have weighted (factor value : Rational) (nonnegative : 0 ≤ factor) (paid : ratAbs value ≤ 2 * radius) :
        ratAbs (factor * value) ≤ factor * (2 * radius) := by
      rw [abs_mul_direct, abs_of_nonnegative nonnegative]
      exact mul_le_mul_of_nonneg_left_direct paid nonnegative
    rw [split, abs_mul_direct, show ratAbs (2 : Rational) = 2 by decide +kernel]
    have sum := (abs_add_le_direct _ _).trans (add_le_add_direct
      ((abs_add_le_direct _ _).trans (add_le_add_direct (weighted _ _ uNonnegative first)
        (weighted _ _ xNonnegative second))) (weighted _ _ yNonnegative third))
    exact (mul_le_mul_of_nonneg_left_direct sum (by decide +kernel)).trans_eq (by dsimp only [u]; ring1)
  have halfDifference (value : Rational) : value - value * half = value * half := by
    calc
      _ = (2 * half) * value - value * half := by rw [h, one_mul]
      _ = _ := by ring1
  have every : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases every direction with axis | axis <;> subst direction
  · rw [controls.partial_zero, ite_eq_left rfl]
    apply upper
    · exact (show (base + xSlope * half) - base = xSlope * half by ring1) ▸ difference e0 v0
    · have pair := difference v1 e0
      have target : (base + xSlope) - (base + xSlope * half) = xSlope * half :=
        (show _ = xSlope - xSlope * half by ring1).trans (halfDifference xSlope)
      exact target ▸ pair
    · exact (show (base + xSlope * half + ySlope * half) - (base + ySlope * half) =
        xSlope * half by ring1) ▸ difference e1 e2
  · rw [controls.partial_one, ite_eq_right (by decide +kernel)]
    apply upper
    · exact (show (base + ySlope * half) - base = ySlope * half by ring1) ▸ difference e2 v0
    · exact (show (base + xSlope * half + ySlope * half) - (base + xSlope * half) =
        ySlope * half by ring1) ▸ difference e1 e0
    · have pair := difference v2 e2
      have target : (base + ySlope) - (base + ySlope * half) = ySlope * half :=
        (show _ = ySlope - ySlope * half by ring1).trans (halfDifference ySlope)
      exact target ▸ pair

end Quadratic

/-- The affine standard parameter direction from each side's start to its finish. -/
@[expose] public def edgeDirection (side : Fin 3) (axis : Fin 2) : Rational :=
  edgePoint side 1 axis - edgePoint side 0 axis

/-- Read the directed velocity of the three retained controls at the original clock. -/
@[expose] public def edgeVelocity (first middle last : Vector3 Rational) (clock : Rational) : Vector3 Rational :=
  ((middle.sub first).scale (2 * (1 - clock))).add ((last.sub middle).scale (2 * clock))

/-- Read the constant clock acceleration of the three retained side controls. -/
@[expose] public def edgeAcceleration (first middle last : Vector3 Rational) : Vector3 Rational :=
  ((last.sub middle).sub (middle.sub first)).scale 2

/-- Reversing the identical quadratic side reverses its velocity. -/
public theorem edgeVelocity_reverse (first middle last : Vector3 Rational) (clock : Rational) :
    edgeVelocity first middle last clock = (edgeVelocity last middle first (1 - clock)).scale (-1) := by
  apply Vector3.ext <;> dsimp only [edgeVelocity, Vector3.sub, Vector3.scale, Vector3.add] <;> ring1

/-- Reversing the identical quadratic side preserves its constant acceleration. -/
public theorem edgeAcceleration_reverse (first middle last : Vector3 Rational) :
    edgeAcceleration first middle last = edgeAcceleration last middle first := by
  apply Vector3.ext <;> dsimp only [edgeAcceleration, Vector3.sub, Vector3.scale] <;> ring1

namespace Quadratic

/-- Differentiate a standard parameter atom once in its actual sparse representation. -/
private theorem derivative_atom_eq (index direction : Fin 2) :
    Sparse.derivative direction (Sparse.atom index) =
      Sparse.constant (if index = direction then 1 else 0) := by
  have both : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases both index with rfl | rfl <;> rcases both direction with rfl | rfl <;> rfl

/-- Every ordered second partial of a standard parameter atom vanishes. -/
private theorem eval_partial_second_atom (outer inner index : Fin 2) (point : Fin 2 → Rational) :
    (((Sparse.atom index).derivative inner).derivative outer).eval point = 0 := by
  rw [derivative_atom_eq, Sparse.eval_partial_constant]

/-- The ordered sparse second partial reads the original quadratic Bernstein coefficients.

Each direction has the three barycentric velocities given by the
negative sum of its two coordinates and the two coordinates themselves.
The second partial is bilinear in those two triples.
-/
private theorem coordinate_second (controls : Quadratic) (read : Vector3 Rational → Rational)
    (point : Fin 2 → Rational) (outer inner : Fin 2) :
    let x := fun axis : Fin 2 => if (0 : Fin 2) = axis then (1 : Rational) else 0
    let y := fun axis : Fin 2 => if (1 : Fin 2) = axis then (1 : Rational) else 0
    let u := fun axis => 0 - x axis - y axis
    let v := fun slot => read (controls.vertices.get slot)
    let e := fun slot => read (controls.sides.get slot)
    (((controls.coordinate read).derivative inner).derivative outer).eval point =
      2 * (u outer * u inner * v 0 + x outer * x inner * v 1 + y outer * y inner * v 2) +
        2 * ((u outer * x inner + u inner * x outer) * e 0 +
          (x outer * y inner + x inner * y outer) * e 1 +
          (y outer * u inner + y inner * u outer) * e 2) := by
  dsimp only [coordinate, blend]
  simp only [-eq_self, -iff_self, Sparse.eval_partial_second_add, Sparse.eval_partial_second_mul,
    Sparse.eval_partial_second_sub, Sparse.eval_partial_second_constant, eval_partial_second_atom,
    Sparse.eval_partial_mul, Sparse.eval_partial_sub, Sparse.eval_partial_constant,
    atom_derivative, Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom]
  ring1

/-- Read all six components of the three affine standard edge directions. -/
private theorem edgeDirection_table :
    edgeDirection 0 0 = 1 ∧ edgeDirection 0 1 = 0 ∧ edgeDirection 1 0 = -1 ∧
      edgeDirection 1 1 = 1 ∧ edgeDirection 2 0 = 0 ∧ edgeDirection 2 1 = -1 := by
  decide +kernel

/-- The two sparse first partials, applied to the actual edge direction, read its side velocity. -/
public theorem coordinate_edgeVelocity (controls : Quadratic) (read : Vector3 Rational → Rational)
    (side : Fin 3) (clock : Rational) (point : Fin 2 → Rational)
    (first : point 0 = edgePoint side clock 0) (second : point 1 = edgePoint side clock 1) :
    let polynomial := controls.coordinate read
    edgeDirection side 0 * (polynomial.derivative 0).eval point +
      edgeDirection side 1 * (polynomial.derivative 1).eval point =
    2 * (1 - clock) * (read (controls.sides.get side) - read (controls.vertices.get side)) +
      2 * clock * (read (controls.vertices.get (Corner.nextPosition side)) - read (controls.sides.get side)) := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have n0 : Corner.nextPosition 0 = 1 := by decide +kernel
  have n1 : Corner.nextPosition 1 = 2 := by decide +kernel
  have n2 : Corner.nextPosition 2 = 0 := by decide +kernel
  obtain ⟨dx0, dy0, dx1, dy1, dx2, dy2⟩ := edgeDirection_table
  have x0 : edgePoint 0 clock 0 = clock := rfl
  have y0 : edgePoint 0 clock 1 = 0 := rfl
  have x1 : edgePoint 1 clock 0 = 1 - clock := rfl
  have y1 : edgePoint 1 clock 1 = clock := rfl
  have x2 : edgePoint 2 clock 0 = 0 := rfl
  have y2 : edgePoint 2 clock 1 = 1 - clock := rfl
  rcases all side with rfl | rfl | rfl
  all_goals
    dsimp only
    rw [controls.partial_zero, controls.partial_one]
    simp only [-eq_self, -iff_self, n0, n1, n2, dx0, dy0, dx1, dy1, dx2, dy2,
      first, second, x0, y0, x1, y1, x2, y2]
    ring1

/-- The actual ordered sparse second partials contract with the same affine edge direction.

The restriction is quadratic in its original clock. The contracted
second derivative reads its same three side controls at every rational
parameter, because the ambient acceleration is constant.
-/
public theorem coordinate_edgeAcceleration (controls : Quadratic) (read : Vector3 Rational → Rational)
    (side : Fin 3) (point : Fin 2 → Rational) :
    let polynomial := controls.coordinate read
    let x := edgeDirection side 0
    let y := edgeDirection side 1
    x * x * ((polynomial.derivative 0).derivative 0).eval point +
      x * y * ((polynomial.derivative 1).derivative 0).eval point +
      y * x * ((polynomial.derivative 0).derivative 1).eval point +
      y * y * ((polynomial.derivative 1).derivative 1).eval point =
    2 * (read (controls.vertices.get (Corner.nextPosition side)) - read (controls.sides.get side) -
      (read (controls.sides.get side) - read (controls.vertices.get side))) := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have n0 : Corner.nextPosition 0 = 1 := by decide +kernel
  have n1 : Corner.nextPosition 1 = 2 := by decide +kernel
  have n2 : Corner.nextPosition 2 = 0 := by decide +kernel
  have yes0 : (if (0 : Fin 2) = 0 then (1 : Rational) else 0) = 1 := by decide +kernel
  have yes1 : (if (1 : Fin 2) = 1 then (1 : Rational) else 0) = 1 := by decide +kernel
  have no0 : (if (0 : Fin 2) = 1 then (1 : Rational) else 0) = 0 := by decide +kernel
  have no1 : (if (1 : Fin 2) = 0 then (1 : Rational) else 0) = 0 := by decide +kernel
  dsimp only
  rw [controls.coordinate_second read _ 0 0, controls.coordinate_second read _ 0 1,
    controls.coordinate_second read _ 1 0, controls.coordinate_second read _ 1 1]
  obtain ⟨dx0, dy0, dx1, dy1, dx2, dy2⟩ := edgeDirection_table
  rcases all side with rfl | rfl | rfl
  all_goals
    simp only [-eq_self, -iff_self, n0, n1, n2, yes0, yes1, no0, no1, dx0, dy0, dx1, dy1, dx2, dy2]
    ring1

end Quadratic

end Purelib.Approximation.Rational.Bernstein.Triangle
