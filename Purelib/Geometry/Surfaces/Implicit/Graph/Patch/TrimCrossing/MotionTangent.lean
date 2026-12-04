module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Turning
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Motion.Tangent

/-! # Original slice readings compared to their retained trim tangent -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {firstFiber lastFiber : Fiber box}
  {firstSlice : Slice patch trim firstFiber} {lastSlice : Slice patch trim lastFiber}
  {first : DerivativeRanges equation box} {last : DerivativeRanges trim box}

/-- The original slice secant fee retains the exact two polynomial residuals and the local slope widths. -/
public def solveTangentAllowance {start finish : Rational}
    (before : firstSlice.Reading start) (after : lastSlice.Reading finish)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) : Rational :=
    let along := clockAxis normal firstSlice.boundaryClock
    let solve := solvingAxis normal firstSlice.boundaryClock
    let tangent := clockCoordinate (!firstSlice.boundaryClock) (before.differential firstJet lastJet).velocity
    let clockStep := lastFiber.base along - firstFiber.base along
    let signed : StrictSign (patch.trimSlopeRange firstSlice.ranges (solvingAxis normal firstSlice.boundaryClock)) :=
      firstSlice.solvingAxis_eq.symm ▸ firstSlice.orientation
    (Fraction.abs (trim.eval after.point - trim.eval before.point) +
        Fraction.abs (equation.eval after.point - equation.eval before.point) *
          (patch.trimResidualRange firstSlice.ranges).magnitude +
        Fraction.abs clockStep * ((patch.trimSlopeRange firstSlice.ranges along).width +
          Fraction.abs tangent * (patch.trimSlopeRange firstSlice.ranges solve).width)) / signed.margin

/-- The original two finite trim tags have the paid tangent secant at the first tag.

The clock step is the difference of the two original fixed fiber
coordinates. The remaining transverse step uses the retained first
tag differential and pays both original equation residuals.
-/
public theorem abs_solve_tangent_defect_le {start finish : Rational}
    (before : firstSlice.Reading start) (after : lastSlice.Reading finish)
    (sameSolve : lastFiber.direction = firstFiber.direction)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) :
    let along := clockAxis normal firstSlice.boundaryClock
    let tangent := clockCoordinate (!firstSlice.boundaryClock) (before.differential firstJet lastJet).velocity
    let clockStep := lastFiber.base along - firstFiber.base along
    Fraction.abs (finish - start - clockStep * tangent) ≤ before.solveTangentAllowance after firstJet lastJet := by
  let along := clockAxis normal firstSlice.boundaryClock
  let solve := solvingAxis normal firstSlice.boundaryClock
  let signed : StrictSign (patch.trimSlopeRange firstSlice.ranges (solvingAxis normal firstSlice.boundaryClock)) :=
    firstSlice.solvingAxis_eq.symm ▸ firstSlice.orientation
  have sameClock : lastSlice.boundaryClock = firstSlice.boundaryClock := by
    unfold boundaryClock
    rw [sameSolve]
  have afterAlong : after.point along = lastFiber.base along := by
    change after.point (clockAxis normal firstSlice.boundaryClock) =
      lastFiber.base (clockAxis normal firstSlice.boundaryClock)
    rw [← sameClock]
    exact after.point_boundaryClock
  have beforeSolve : before.point solve = start := by
    change before.point (solvingAxis normal firstSlice.boundaryClock) = _
    rw [firstSlice.solvingAxis_eq]
    exact before.point_clock
  have afterSolve : after.point solve = finish := by
    change after.point (solvingAxis normal firstSlice.boundaryClock) = _
    rw [firstSlice.solvingAxis_eq, ← sameSolve]
    exact after.point_clock
  have paid := patch.abs_trim_solve_tangent_defect_le firstSlice.ranges signed before.point_inside after.point_inside
    (surfaceJet := firstJet) (clipJet := lastJet) (before.differential firstJet lastJet)
  dsimp only at paid
  unfold solveTangentAllowance
  rwa [before.point_boundaryClock, afterAlong, beforeSolve, afterSolve] at paid

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading
