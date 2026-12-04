module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Calibration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Interpolation

import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Jacobian.Boundary.SurfaceReference

/-- The actual retained composed coframe has its genuine zero lower-left coordinate at every terminal point. -/
private theorem terminal_lower_left (index : Fin 6) (time : Rational) :
    (Matrix.map (fun table => table.eval (Point.environment (⟨1, time⟩ : Point Rational)))
      (matrices index)).c = 0 := by
  have original := congrArg Matrix.c (matrix_value index (⟨1, time⟩ : Canonical)).2
  change _ = _ * (RationalFunction.constant 0).eval _ at original
  exact original.trans ((congrArg (fun value => _ * value) (RationalFunction.eval_constant _ _)).trans (mul_zero _))

/-- The same original terminal edge is the varying triangular action on its retained forward raw3 edge.

Both polynomial paths remain their actual supplied whole-side owners.
The frame entries come from the original composed matrix cache, including
its retained denominator square; no fixed metric or endpoint-only action
replaces the whole varying coefficient law.
-/
private theorem terminal_triangular (index : Fin 6) (time : Rational) :
    let value := Matrix.map (fun table => table.eval (Point.environment (⟨1, time⟩ : Point Rational)))
      (matrices index)
    Path.value ((whole index).edges 1) (1 : Rational) time = Pair.scale 1
      ⟨value.a * (Path.value ((whole index).edges 3) 1 time).re +
          value.b * (Path.value ((whole index).edges 3) 1 time).im,
        value.d * (Path.value ((whole index).edges 3) 1 time).im⟩ := by
  have terminal := (whole index).value 1 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.1, parameters.2.2.2.1, NativeFrame.Interpolation.right_parameter] at terminal
  have actual := realized index (⟨1, time⟩ : Canonical)
  change Grid.image (coordinates index 0) (coordinates index 1) ⟨1, time⟩ =
    Point.Vector.transform (Matrix.identityInterpolation
      (Matrix.map (fun table => table.eval (Point.environment (⟨1, time⟩ : Point Rational)))
        (matrices index)) 1)
      (⟨(rays index).x.eval (Point.environment (⟨1, time⟩ : Point Rational)),
        (rays index).y.eval (Point.environment (⟨1, time⟩ : Point Rational))⟩ : Point Rational) at actual
  rewrite [Matrix.identityInterpolation_one, rays_original index (⟨1, time⟩ : Canonical)] at actual
  have reading := terminal.trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual)
  dsimp only
  rewrite [Calibration.raw_value index time, Pair.scale_one]
  have first := congrArg Pair.re reading
  have last := congrArg Pair.im reading
  apply Pair.ext
  · exact first
  · change _ = _ * (inputRay index time).x + _ * (inputRay index time).y at last
    rewrite [terminal_lower_left, zero_mul, zero_add] at last
    exact last

/-- The old per-occurrence Horner ceiling pays the varying mixed entry alongside both genuine positive diagonals. -/
private theorem terminal_bounds (index : Fin 6) (time : Rational) (lower : 0 ≤ time) (beforeOne : time ≤ 1) :
    let value := Matrix.map (fun table => table.eval (Point.environment (⟨1, time⟩ : Point Rational)))
      (matrices index)
    1 ≤ value.a ∧ 1 ≤ value.d ∧ value.b ^ 2 ≤ upper index := by
  let value := Matrix.map (fun table => table.eval (Point.environment (⟨1, time⟩ : Point Rational)))
    (matrices index)
  have inside : Box.unit.Contains (⟨1, time⟩ : Canonical) :=
    ⟨by change (0 : Rational) ≤ 1; decide, by change (1 : Rational) ≤ 1; decide, lower, beforeOne⟩
  have diagonal := diagonal_lower index (⟨1, time⟩ : Canonical) inside
  have nonnegative : 0 ≤ value.a ^ 2 + value.c ^ 2 + value.d ^ 2 :=
    (show (0 : Rational) = (0 + 0) + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct value.a) (Arithmetic.sq_nonneg_direct value.c))
        (Arithmetic.sq_nonneg_direct value.d))
  have mixed : value.b ^ 2 ≤ value.a ^ 2 + value.b ^ 2 + value.c ^ 2 + value.d ^ 2 :=
    (show value.b ^ 2 = value.b ^ 2 + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl (value.b ^ 2)) nonnegative).trans_eq (by ring1))
  exact ⟨diagonal.1, diagonal.2.1,
    mixed.trans (entry_upper index (⟨1, time⟩ : Canonical) inside)⟩

/-- The same six independent raw and terminal scans retain counts, raw indices and both open endpoint carries.

The actual varying triangular coframe and retained coefficient budgets
derive these readings from the original scanner engine. An individual
side or exterior need not close, so no per-occurrence equality of full
lifted turns is asserted and no varying frame correction is erased.
-/
private theorem triangular_readings (index : Fin 6) :
    ((whole index).comparisons.get 1).traversal.crossings =
        ((whole index).comparisons.get 3).traversal.crossings ∧
      ((whole index).edges 1).doubledWinding = ((whole index).edges 3).doubledWinding ∧
      ((whole index).comparisons.get 1).traversal.turn.winding -
          ((whole index).comparisons.get 3).traversal.turn.winding =
        Direction.branchCarry ((whole index).comparisons.get 3).traversal.initial.direction
            ((whole index).comparisons.get 3).traversal.terminal.direction -
          Direction.branchCarry ((whole index).comparisons.get 1).traversal.initial.direction
            ((whole index).comparisons.get 1).traversal.terminal.direction := by
  let values := fun time => Matrix.map
    (fun table => table.eval (Point.environment (⟨1, time⟩ : Point Rational))) (matrices index)
  have interval : ((whole index).comparisons.get 1).interval = ((whole index).comparisons.get 3).interval := by
    apply (Purelib.Data.Rat.Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨(comparison_interval index 1).1.trans (comparison_interval index 3).1.symm,
      (comparison_interval index 1).2.trans (comparison_interval index 3).2.symm⟩
  have proper : ((whole index).comparisons.get 3).interval.lower <
      ((whole index).comparisons.get 3).interval.upper := by
    rewrite [(comparison_interval index 3).1, (comparison_interval index 3).2]
    decide
  have bounded (time : Rational) (inside : ((whole index).comparisons.get 3).interval.Contains time) :
      1 ≤ (values time).a ∧ 1 ≤ (values time).d ∧ (values time).b ^ 2 ≤ upper index := by
    change ((whole index).comparisons.get 3).interval.lower ≤ time ∧
      time ≤ ((whole index).comparisons.get 3).interval.upper at inside
    rewrite [(comparison_interval index 3).1, (comparison_interval index 3).2] at inside
    exact terminal_bounds index time inside.1 inside.2
  have actual := Path.Winding.Comparison.positive_triangular_readings
    ((whole index).comparisons.get 3) ((whole index).comparisons.get 1) interval proper
    (fun time => (values time).a) (fun time => (values time).b) (fun time => (values time).d)
    (fun _ => 1) 1 1 (upper index) (by decide) (by decide) (upper_nonnegative index)
    bounded (fun _ _ => by decide) (fun time _ => terminal_triangular index time)
  exact ⟨actual.1, actual.2.1, actual.2.2.1⟩

end Coframe.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
