module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Boundary.Refinement
public import Purelib.Geometry.Rational.Box.Hull
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat (AccuracyRequest)
/-! # Cleared Legendre parameter rectangles between original endpoints -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (le_of_not_gt_direct)
open Purelib.Geometry.Rational

/-- The exact coordinate hull of the two original parameter points. -/
@[expose] def endpointBox (source target : Canonical) : Box :=
  Box.Hull.hull (Box.Point.pointBox source) (Box.Point.pointBox target)

/-- The directions of both coordinates from the original source to the original target.

A tied coordinate is kept in the increasing direction and still supplies
its actual stationary ordinary axis.
-/
@[expose] def endpointOrientation (source target : Canonical) : Orientation :=
  ⟨decide (target.re < source.re), decide (target.im < source.im)⟩

/-- The selected sign reads both actual rational values from their ordered interval. -/
private theorem orientedEndpoints (source target : Rational) :
    Orientation.first (decide (target < source)) (min source target) (max source target) = source ∧
      Orientation.last (decide (target < source)) (min source target) (max source target) = target := by
  by_cases descending : target < source
  · rw [decide_eq_true descending, Basic.min_eq_right descending.le, Basic.max_eq_left descending.le]
    exact ⟨rfl, rfl⟩
  · have ordered : source ≤ target := le_of_not_gt_direct descending
    rw [decide_eq_false descending, Basic.min_eq_left ordered, Basic.max_eq_right ordered]
    exact ⟨rfl, rfl⟩

/-- The oriented hull starts at its literal original source parameter. -/
theorem endpointOrientation_start (source target : Canonical) :
    (endpointOrientation source target).start (endpointBox source target) = source :=
  ext (orientedEndpoints source.re target.re).1 (orientedEndpoints source.im target.im).1

/-- The oriented hull finishes at its literal original target parameter. -/
theorem endpointOrientation_finish (source target : Canonical) :
    (endpointOrientation source target).finish (endpointBox source target) = target :=
  ext (orientedEndpoints source.re target.re).2 (orientedEndpoints source.im target.im).2

set_option genInjectivity false in
/-- A cleared oriented rectangle between two original Legendre parameters.

The cached box is their exact coordinate hull, including tied or equal
coordinates. Both clearances belong to that same hull and are reused for
either of the two ordered boundary paths.
-/
structure Between (source target : Canonical) where
  /-- The actual coordinate hull used by both pole inspections. -/
  box : Box
  /-- The cached hull is the one computed from the actual endpoints. -/
  box_eq : box = endpointBox source target
  /-- The two cached traversal signs from source to target. -/
  orientation : Orientation
  /-- The saved signs are the ones selected from the original coordinates. -/
  orientation_eq : orientation = endpointOrientation source target
  /-- The cached positive exclusion margin at the zero parameter. -/
  zero : Box.OutsideSide.Prepared box 0
  /-- The cached positive exclusion margin at the one parameter. -/
  one : Box.OutsideSide.Prepared box 1

constructive_injectivity Between

namespace Between

set_option genInjectivity false in
/-- The outcome of testing the original coordinate hull at both excluded parameters.

When an excluded parameter is contained, the result keeps both literal
point tests and identifies which sufficient rectangle condition fails.
The source and target remain available for other admissible deformations.
-/
inductive Attempt (source target : Canonical) where
  /-- Both original pole margins have been acquired on the same coordinate hull. -/
  | cleared (rectangle : Between source target)
  /-- At least one of the original excluded parameters is contained in this hull. -/
  | containsPole
      (box : Box) (box_eq : box = endpointBox source target)
      (zero : Box.PointExclusion box 0) (one : Box.PointExclusion box 1)
      (contained : box.Contains 0 ∨ box.Contains 1)

constructive_injectivity Attempt

/-- Inspect the original hull once and retain the two actual exclusion results.

The successful branch computes its orientation from the original endpoints.
The containment branch supplies the violated box clearance condition,
including a pole on the boundary of the closed rectangle.
-/
def check (source target : Canonical) : Attempt source target :=
  let box := endpointBox source target
  match Box.inspectPoint box 0, Box.inspectPoint box 1 with
  | .inconclusive insideZero, one =>
      .containsPole box rfl (.inconclusive insideZero) one (.inl insideZero)
  | .apart zero, .inconclusive insideOne =>
      .containsPole box rfl (.apart zero) (.inconclusive insideOne) (.inr insideOne)
  | .apart zero, .apart one =>
      .cleared ⟨box, rfl, endpointOrientation source target, rfl, zero, one⟩

variable {source target : Canonical} (rectangle : Between source target)

/-- The cached oriented hull starts at the claimed source index. -/
theorem source_eq : rectangle.orientation.start rectangle.box = source :=
  (congrArg₂ Orientation.start rectangle.orientation_eq rectangle.box_eq).trans
    (endpointOrientation_start source target)

/-- The cached oriented hull ends at the claimed target index. -/
theorem target_eq : rectangle.orientation.finish rectangle.box = target :=
  (congrArg₂ Orientation.finish rectangle.orientation_eq rectangle.box_eq).trans
    (endpointOrientation_finish source target)

/-- Both original oriented boundary orders use the same two cached box clearance witnesses. -/
def axisSafety (horizontalFirst trailing : Bool) :
    AxisSegment.Safe (rectangle.orientation.boundaryAxis rectangle.box horizontalFirst trailing) :=
  rectangle.orientation.boundaryAxisSafe rectangle.box rectangle.zero rectangle.one horizontalFirst trailing

/-- Read the actual two-axis boundary path in the selected order at the original endpoint indices.

The ordinary path uses the original box and signs and retains both axes,
including a stationary axis on a degenerate coordinate rectangle.
-/
def boundary (horizontalFirst : Bool) : SafePath source target :=
  cast (congrArg₂ SafePath rectangle.source_eq rectangle.target_eq)
    (rectangle.orientation.boundaryPath rectangle.box horizontalFirst
      (rectangle.axisSafety horizontalFirst false) (rectangle.axisSafety horizontalFirst true))

/-- Reindexing the selected boundary retains its entire original ordinary path. -/
theorem boundary_heq (horizontalFirst : Bool) :
    HEq (rectangle.boundary horizontalFirst)
      (rectangle.orientation.boundaryPath rectangle.box horizontalFirst
        (rectangle.axisSafety horizontalFirst false) (rectangle.axisSafety horizontalFirst true)) :=
  cast_heq (congrArg₂ SafePath rectangle.source_eq rectangle.target_eq) _

/-- Choose one paid grid for both original boundary orders of this cleared endpoint rectangle.

All four coarse selectors read the safety certificates of the actual signed
axes. The retained allocation prepares either order, or both in one call
with a strict endpoint comparison on their ordinary axis caches.
-/
def allocate (depthFloor : Nat) (initial : Data.Vector Canonical 2) (request : AccuracyRequest) :
    BoundaryAllocation rectangle.axisSafety rectangle.zero rectangle.one depthFloor initial request :=
  allocateBoundary rectangle.axisSafety rectangle.zero rectangle.one depthFloor initial request

end Between

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
