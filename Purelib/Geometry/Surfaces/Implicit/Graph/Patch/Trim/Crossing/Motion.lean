module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Turning
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Motion
import Purelib.Data.Rat.Interval.Arithmetic.Width

/-! # Motion between retained original trim slices -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {firstFiber lastFiber : Fiber box}
  {firstSlice : Slice patch trim firstFiber} {lastSlice : Slice patch trim lastFiber}

/-- Compare the actual retained transverse positions on two original neighboring clock slices.

The outer clock difference comes from the two original fiber bases. Both
polynomial residual gaps use the exact physical tags retained by the two
readings. The first slice's certified sign applies throughout the common
original chart, so the proof allows independent finite bracket depths.
-/
public theorem abs_solve_step_le {start finish : Rational}
    (first : firstSlice.Reading start) (last : lastSlice.Reading finish)
    (sameSolve : lastFiber.direction = firstFiber.direction) :
    let along := clockAxis normal firstSlice.boundaryClock
    Fraction.abs (finish - start) ≤
      (Fraction.abs (trim.eval last.point - trim.eval first.point) +
        Fraction.abs (lastFiber.base along - firstFiber.base along) *
          (patch.trimSlopeRange firstSlice.ranges along).magnitude +
        Fraction.abs (equation.eval last.point - equation.eval first.point) *
          (patch.trimResidualRange firstSlice.ranges).magnitude) /
        firstSlice.orientation.margin := by
  let along := clockAxis normal firstSlice.boundaryClock
  have sameClock : lastSlice.boundaryClock = firstSlice.boundaryClock := by
    unfold boundaryClock
    rw [sameSolve]
  have lastClock : last.point along = lastFiber.base along := by
    rw [show along = clockAxis normal lastSlice.boundaryClock by rw [sameClock]]
    exact last.point_boundaryClock
  have paid := patch.abs_trim_solve_step_le firstSlice.ranges firstSlice.boundaryClock
    (firstSlice.solvingAxis_eq.symm ▸ firstSlice.orientation) first.point_inside last.point_inside
  have margin : (firstSlice.solvingAxis_eq.symm ▸ firstSlice.orientation :
      StrictSign (patch.trimSlopeRange firstSlice.ranges (solvingAxis normal firstSlice.boundaryClock))).margin =
        firstSlice.orientation.margin := by
    have same (a b : Fin 3) (eq : a = b) (sign : StrictSign (patch.trimSlopeRange firstSlice.ranges b)) :
        (eq.symm ▸ sign : StrictSign (patch.trimSlopeRange firstSlice.ranges a)).margin = sign.margin := by
      cases eq
      rfl
    exact same _ _ firstSlice.solvingAxis_eq firstSlice.orientation
  have firstSolve : first.point (solvingAxis normal firstSlice.boundaryClock) = start := by
    rw [firstSlice.solvingAxis_eq]
    exact first.point_clock
  have lastSolve : last.point (solvingAxis normal firstSlice.boundaryClock) = finish := by
    rw [firstSlice.solvingAxis_eq, ← sameSolve]
    exact last.point_clock
  dsimp only at paid
  rw [firstSolve, lastSolve, lastClock, first.point_boundaryClock, margin] at paid
  exact paid

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading
