module

public import Purelib.Approximation.Rational.Bernstein.Triangle.Metric
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# The exact midpoint second-form defect on a rational sphere

The three retained points of a quadratic side determine its midpoint
velocity and acceleration. Their squared-radius residuals pay the
second normal derivative and squared tangent discrepancy, with a
quartic remainder from the same side acceleration.
-/

namespace Purelib.Approximation.Rational.Bernstein.Triangle.Quadratic

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The rational sagitta numerator of the same two endpoints and observed midpoint. -/
public def sagitta (first middle last : Vector3 Rational) : Vector3 Rational :=
  (first.add last).sub (middle.scale 2)

/-- The midpoint velocity equals the endpoint chord, and the acceleration is four sagittas. -/
private theorem midpoint_jets (first middle last : Vector3 Rational) :
    edgeVelocity first (midpointControl first middle last) last (1 / 2) = last.sub first ∧
      edgeAcceleration first (midpointControl first middle last) last = (sagitta first middle last).scale 4 := by
  have complement : (1 : Rational) - 1 / 2 = 1 / 2 := by decide +kernel
  have twice : (2 : Rational) * (1 / 2) = 1 := by decide +kernel
  constructor
  · unfold edgeVelocity
    rw [complement, twice]
    apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale, Vector3.sub] <;> ring1
  · have scalar (a m b : Rational) :
        2 * (b - (2 * m + -(1 / 2) * (a + b)) -
          (2 * m + -(1 / 2) * (a + b) - a)) = 4 * (a + b - 2 * m) := by
      calc
        _ = 4 * (a + b - 2 * m) + 2 * ((2 : Rational) * (1 / 2) - 1) * (a + b) := by ring1
        _ = _ := by rw [twice]; ring1
    unfold edgeAcceleration sagitta
    rw [midpointControl_coordinates]
    exact Vector3.ext (scalar first.t middle.t last.t) (scalar first.r middle.r last.r)
      (scalar first.s middle.s last.s)

/-- The sphere's second-form defect equals the original node residuals with an exact quartic correction.

The sphere radius is squared throughout. The supplied middle vector
must be the actual interpolated midpoint for this original side.
-/
public theorem midpoint_sphereDefect_eq (controls : Quadratic) (side : Fin 3)
    (center middle : Vector3 Rational) (radiusSq : Rational)
    (interpolates : controls.sides.get side = midpointControl (controls.vertices.get side) middle
      (controls.vertices.get (Corner.nextPosition side))) :
    let first := controls.vertices.get side
    let last := controls.vertices.get (Corner.nextPosition side)
    let residual := fun point : Vector3 Rational => (point.sub center).quadrance - radiusSq
    (middle.sub center).dot (controls.accelerationOnEdge side) + (controls.velocityOnEdge side (1 / 2)).quadrance =
      2 * (residual first + residual last - 2 * residual middle) - (sagitta first middle last).quadrance := by
  dsimp only
  rw [controls.accelerationOnEdge_controls, controls.velocityOnEdge_controls, interpolates,
    (midpoint_jets _ middle _).1, (midpoint_jets _ middle _).2]
  dsimp only [sagitta, Vector3.quadrance, Vector3.dot, Vector3.add, Vector3.sub, Vector3.scale]
  ring1

/-- The absolute midpoint second-form defect is paid by the three original radius residuals and the sagitta square. -/
public theorem midpoint_sphereDefect_abs_le (controls : Quadratic) (side : Fin 3)
    (center middle : Vector3 Rational) (radiusSq : Rational)
    (interpolates : controls.sides.get side = midpointControl (controls.vertices.get side) middle
      (controls.vertices.get (Corner.nextPosition side))) :
    let first := controls.vertices.get side
    let last := controls.vertices.get (Corner.nextPosition side)
    let residual := fun point : Vector3 Rational => Fraction.abs ((point.sub center).quadrance - radiusSq)
    Fraction.abs ((middle.sub center).dot (controls.accelerationOnEdge side) +
      (controls.velocityOnEdge side (1 / 2)).quadrance) ≤
      2 * (residual first + residual last + 2 * residual middle) + (sagitta first middle last).quadrance := by
  dsimp only
  rw [controls.midpoint_sphereDefect_eq side center middle radiusSq interpolates]
  let first := (controls.vertices.get side).sub center
  let last := (controls.vertices.get (Corner.nextPosition side)).sub center
  let centeredMiddle := middle.sub center
  let a := first.quadrance - radiusSq
  let b := last.quadrance - radiusSq
  let c := centeredMiddle.quadrance - radiusSq
  -- Use the absolute sum on the exact two scalar contributions before bounding the node terms.
  change Fraction.abs (2 * (a + b - 2 * c) -
    (sagitta (controls.vertices.get side) middle (controls.vertices.get (Corner.nextPosition side))).quadrance) ≤ _
  have residuals : Fraction.abs (a + b - 2 * c) ≤ Fraction.abs a + Fraction.abs b + 2 * Fraction.abs c := by
    rw [show a + b - 2 * c = a + b + -(2 * c) by ring1]
    refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (abs_add_le_direct _ _) ?_)
    rw [abs_neg_direct, abs_mul_direct, show Fraction.abs (2 : Rational) = 2 by decide +kernel]
  have bound (e : Rational) (positive : 0 ≤ e) :
      Fraction.abs (2 * (a + b - 2 * c) - e) ≤ 2 * (Fraction.abs a + Fraction.abs b + 2 * Fraction.abs c) + e := by
    rw [show 2 * (a + b - 2 * c) - e = 2 * (a + b - 2 * c) + -e by ring1]
    refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ?_ ?_)
    · rw [abs_mul_direct, show Fraction.abs (2 : Rational) = 2 by decide +kernel]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct residuals (by decide +kernel)
    · rw [abs_neg_direct, abs_of_nonnegative positive]
  exact bound _ (Vector3.Rational.quadrance_nonneg _)

/-- The same retained midpoint has acceleration of squared magnitude sixteen times its sagitta square. -/
public theorem midpoint_acceleration_quadrance (controls : Quadratic) (side : Fin 3) (middle : Vector3 Rational)
    (interpolates : controls.sides.get side = midpointControl (controls.vertices.get side) middle
      (controls.vertices.get (Corner.nextPosition side))) :
    (controls.accelerationOnEdge side).quadrance =
      16 * (sagitta (controls.vertices.get side) middle
        (controls.vertices.get (Corner.nextPosition side))).quadrance := by
  rw [controls.accelerationOnEdge_controls, interpolates, (midpoint_jets _ middle _).2, Vector3.quadrance_scale,
    show (4 : Rational) ^ 2 = 16 by decide +kernel]

end Purelib.Approximation.Rational.Bernstein.Triangle.Quadratic
