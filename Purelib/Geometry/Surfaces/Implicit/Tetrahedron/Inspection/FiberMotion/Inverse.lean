module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion
-- Read the original motion and its two clock definitions in the inverse proof.
import Purelib.Geometry.Space.Tetrahedron.Slice
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs

/-! # The exact finite inverse on the original admitted tetrahedral fiber -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (midpoint)
open Interval.SplitTransport
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {inspection : Inspection equation box index} {point : Barycentric}

/-- Read the original admitted crossing at an interior clock of the same normalized fiber. -/
public def onFiber (saved : inspection.CrossingAt point) (clock : Rational) (positive : 0 < clock)
    (below : clock < 1) : inspection.CrossingAt (saved.fiber.atTime clock positive.le below.le) :=
  ⟨saved.attempt, saved.original, saved.admitted, saved.fiber.atTime_mixed positive below⟩

/-- Normalizing the shifted point recovers both original endpoint weights at each original vertex. -/
public theorem onFiber_weights (saved : inspection.CrossingAt point) {clock : Rational} (positive : 0 < clock)
    (below : clock < 1) (vertex : Fin 4) :
    let shifted := saved.onFiber clock positive below
    shifted.fiber.first.weight vertex = saved.fiber.first.weight vertex ∧
      shifted.fiber.last.weight vertex = saved.fiber.last.weight vertex :=
  saved.fiber.atTime_fiber_weight positive below vertex

/-- The shifted crossing keeps the clock used to select it on the original fiber. -/
public theorem onFiber_time (saved : inspection.CrossingAt point) {clock : Rational} (positive : 0 < clock)
    (below : clock < 1) : (saved.onFiber clock positive below).time = clock :=
  saved.fiber.atTime_mass clock positive.le below.le

/-- The affine interpolant vanishes at the same clock after changing the point on this fiber. -/
public theorem onFiber_affineClock (saved : inspection.CrossingAt point) {clock : Rational}
    (positive : 0 < clock) (below : clock < 1) :
    (saved.onFiber clock positive below).affineClock = saved.affineClock := by
  let shifted := saved.onFiber clock positive below
  let values := inspection.readings.value
  have first : shifted.fiber.first.affine values = saved.fiber.first.affine values :=
    sumFin_congr (fun vertex => congrArg (fun weight => weight * values vertex)
      (saved.onFiber_weights positive below vertex).1)
  have last : shifted.fiber.last.affine values = saved.fiber.last.affine values :=
    sumFin_congr (fun vertex => congrArg (fun weight => weight * values vertex)
      (saved.onFiber_weights positive below vertex).2)
  change -(shifted.fiber.first.affine values) /
    (shifted.fiber.last.affine values - shifted.fiber.first.affine values) =
      -(saved.fiber.first.affine values) / (saved.fiber.last.affine values - saved.fiber.first.affine values)
  rw [first, last]

/-- The exact original polynomial bracket is unchanged after changing the point on its fiber. -/
public theorem onFiber_rootInterval (saved : inspection.CrossingAt point) {clock : Rational}
    (positive : 0 < clock) (below : clock < 1) (depth : Nat) :
    (saved.onFiber clock positive below).rootInterval depth = saved.rootInterval depth := by
  let shifted := saved.onFiber clock positive below
  let vertices := box.tetrahedronVertices index
  have first := Barycentric.position_of_weights shifted.fiber.first saved.fiber.first vertices
    (fun vertex => (saved.onFiber_weights positive below vertex).1)
  have last := Barycentric.position_of_weights shifted.fiber.last saved.fiber.last vertices
    (fun vertex => (saved.onFiber_weights positive below vertex).2)
  have brackets := shifted.admitted.faceSigns.crossing_agrees saved.admitted.faceSigns
    (saved.fiber.atTime clock positive.le below.le) point shifted.mixed saved.mixed first last depth
  exact brackets.1

/-- Finite root midpoints agree whenever an interior point is read on the same original fiber. -/
public theorem onFiber_rootClock (saved : inspection.CrossingAt point) {clock : Rational}
    (positive : 0 < clock) (below : clock < 1) (depth : Nat) :
    (saved.onFiber clock positive below).rootClock depth = saved.rootClock depth :=
  congrArg midpoint (saved.onFiber_rootInterval positive below depth)

/-- Interchange the finite polynomial midpoint and affine split on this original fiber. -/
@[expose] public def unmovedClock (saved : inspection.CrossingAt point) (depth : Nat) (clock : Rational) : Rational :=
  map (saved.rootClock depth) saved.affineClock clock

/-- Reversing the forward clock returns the exact input clock. -/
public theorem unmovedClock_movedClock (saved : inspection.CrossingAt point) (depth : Nat) (clock : Rational) :
    saved.unmovedClock depth (saved.movedClock depth clock) = clock :=
  saved.movedClock_inverse depth clock

/-- Moving a reversed clock returns the exact input clock. -/
public theorem movedClock_unmovedClock (saved : inspection.CrossingAt point) (depth : Nat) (clock : Rational) :
    saved.movedClock depth (saved.unmovedClock depth clock) = clock :=
  reverse_map (saved.rootClock_inside depth).1 (saved.rootClock_inside depth).2
    saved.affineClock_inside.1 saved.affineClock_inside.2

/-- The reversed interior clock still lies strictly between the original complementary faces. -/
public theorem unmovedClock_inside (saved : inspection.CrossingAt point) (depth : Nat) :
    0 < saved.unmovedClock depth saved.time ∧ saved.unmovedClock depth saved.time < 1 := by
  have affine := saved.affineClock_inside
  have root := saved.rootClock_inside depth
  have ends := endpoints (b := saved.affineClock) root.1 root.2
  exact ⟨ends.1.symm.trans_lt (increasing root.1 root.2 affine.1 affine.2 saved.mixed.2),
    (increasing root.1 root.2 affine.1 affine.2 saved.mixed.clock_lt_one).trans_eq ends.2⟩

/-- Move the point backward along its original tetrahedral fiber. -/
@[expose] public def unmove (saved : inspection.CrossingAt point) (depth : Nat) : Barycentric :=
  let inside := saved.unmovedClock_inside depth
  saved.fiber.atTime (saved.unmovedClock depth saved.time) inside.1.le inside.2.le

/-- The backward point's true mass is the exact inverse clock value. -/
public theorem unmove_mass (saved : inspection.CrossingAt point) (depth : Nat) :
    (saved.unmove depth).mass inspection.readings.label true = saved.unmovedClock depth saved.time :=
  saved.fiber.atTime_mass _ (saved.unmovedClock_inside depth).1.le (saved.unmovedClock_inside depth).2.le

/-- Keep the original admitted inspection after exactly the existing forward motion. -/
public def moveCrossing (saved : inspection.CrossingAt point) (depth : Nat) :
    inspection.CrossingAt (saved.move depth) :=
  let inside := saved.movedClock_inside depth
  saved.onFiber (saved.movedClock depth saved.time) inside.1 inside.2

/-- Keep the original admitted inspection after moving the point backward. -/
public def unmoveCrossing (saved : inspection.CrossingAt point) (depth : Nat) :
    inspection.CrossingAt (saved.unmove depth) :=
  let inside := saved.unmovedClock_inside depth
  saved.onFiber (saved.unmovedClock depth saved.time) inside.1 inside.2

/-- The forward motion followed by its inverse recovers each original barycentric weight. -/
public theorem unmove_move_weight (saved : inspection.CrossingAt point) (depth : Nat) (vertex : Fin 4) :
    ((saved.moveCrossing depth).unmove depth).weight vertex = point.weight vertex := by
  let shifted := saved.moveCrossing depth
  let inside := saved.movedClock_inside depth
  have root : shifted.rootClock depth = saved.rootClock depth :=
    saved.onFiber_rootClock inside.1 inside.2 depth
  have affine : shifted.affineClock = saved.affineClock :=
    saved.onFiber_affineClock inside.1 inside.2
  have read : shifted.time = saved.movedClock depth saved.time := saved.move_mass depth
  have clock : shifted.unmovedClock depth shifted.time = saved.time := by
    unfold unmovedClock
    rw [root, affine, read]
    exact saved.unmovedClock_movedClock depth saved.time
  have ends : shifted.fiber.first.weight vertex = saved.fiber.first.weight vertex ∧
      shifted.fiber.last.weight vertex = saved.fiber.last.weight vertex :=
    saved.onFiber_weights inside.1 inside.2 vertex
  unfold unmove
  rw [shifted.fiber.atTime_weight, clock, ends.1, ends.2]
  exact (saved.fiber.atTime_weight saved.time saved.mixed.2.le saved.mixed.clock_lt_one.le vertex).symm.trans
    (point.fiber_atTime_weight inspection.readings.label saved.mixed vertex)

/-- The inverse followed by the forward motion recovers each original barycentric weight. -/
public theorem move_unmove_weight (saved : inspection.CrossingAt point) (depth : Nat) (vertex : Fin 4) :
    ((saved.unmoveCrossing depth).move depth).weight vertex = point.weight vertex := by
  let shifted := saved.unmoveCrossing depth
  let inside := saved.unmovedClock_inside depth
  have root : shifted.rootClock depth = saved.rootClock depth :=
    saved.onFiber_rootClock inside.1 inside.2 depth
  have affine : shifted.affineClock = saved.affineClock :=
    saved.onFiber_affineClock inside.1 inside.2
  have read : shifted.time = saved.unmovedClock depth saved.time := saved.unmove_mass depth
  have clock : shifted.movedClock depth shifted.time = saved.time := by
    unfold movedClock
    rw [root, affine, read]
    exact saved.movedClock_unmovedClock depth saved.time
  have ends : shifted.fiber.first.weight vertex = saved.fiber.first.weight vertex ∧
      shifted.fiber.last.weight vertex = saved.fiber.last.weight vertex :=
    saved.onFiber_weights inside.1 inside.2 vertex
  unfold move
  rw [shifted.fiber.atTime_weight, clock, ends.1, ends.2]
  exact (saved.fiber.atTime_weight saved.time saved.mixed.2.le saved.mixed.clock_lt_one.le vertex).symm.trans
    (point.fiber_atTime_weight inspection.readings.label saved.mixed vertex)

/-- Moving forward and then backward gives the same original spatial point. -/
public theorem unmove_move_position (saved : inspection.CrossingAt point) (depth : Nat) :
    ((saved.moveCrossing depth).unmove depth).position (box.tetrahedronVertices index) =
      point.position (box.tetrahedronVertices index) :=
  Barycentric.position_of_weights _ _ _ (saved.unmove_move_weight depth)

/-- Moving backward and then forward gives the same original spatial point. -/
public theorem move_unmove_position (saved : inspection.CrossingAt point) (depth : Nat) :
    ((saved.unmoveCrossing depth).move depth).position (box.tetrahedronVertices index) =
      point.position (box.tetrahedronVertices index) :=
  Barycentric.position_of_weights _ _ _ (saved.move_unmove_weight depth)

/-- Every forward clock moves by at most the displacement between the two original splits. -/
public theorem movedClock_displacement_le (saved : inspection.CrossingAt point) (depth : Nat) {clock : Rational}
    (inside : 0 ≤ clock ∧ clock ≤ 1) :
    Fraction.abs (saved.movedClock depth clock - clock) ≤ Fraction.abs (saved.rootClock depth - saved.affineClock) := by
  have affine := saved.affineClock_inside
  have paid := target_difference_le (first := saved.rootClock depth) (last := saved.affineClock)
    affine.1 affine.2 inside
  rw [map_self affine.1 affine.2] at paid
  exact paid

/-- Every inverse clock has the same uniform displacement bound as the forward clock. -/
public theorem unmovedClock_displacement_le (saved : inspection.CrossingAt point) (depth : Nat) {clock : Rational}
    (inside : 0 ≤ clock ∧ clock ≤ 1) :
    Fraction.abs (saved.unmovedClock depth clock - clock) ≤
      Fraction.abs (saved.rootClock depth - saved.affineClock) := by
  have root := saved.rootClock_inside depth
  have paid := target_difference_le (first := saved.affineClock) (last := saved.rootClock depth)
    root.1 root.2 inside
  rw [map_self root.1 root.2, Bounds.Abs.abs_sub_comm_direct saved.affineClock (saved.rootClock depth)] at paid
  exact paid

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt
