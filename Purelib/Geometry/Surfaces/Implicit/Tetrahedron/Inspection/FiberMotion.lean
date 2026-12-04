module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
public import Purelib.Data.Rat.Interval.SplitTransport
import Purelib.Tactic.Ring

/-! # Finite motion between the affine and polynomial crossings of an original fiber -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket midpoint lower_le_midpoint midpoint_le_upper lower_lt_midpoint midpoint_lt_upper)
open Interval.SplitTransport
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {inspection : Inspection equation box index} {point : Barycentric}

/-- The oriented segment with the original normalized false and true barycentric endpoints. -/
public abbrev fiber (saved : inspection.CrossingAt point) : TetraFiber inspection.readings.label :=
  point.fiber inspection.readings.label saved.mixed

/-- The original affine interpolant vanishes at this interior clock. -/
@[expose] public def affineClock (saved : inspection.CrossingAt point) : Rational :=
  saved.fiber.affineZero inspection.readings.value

/-- Each endpoint reads the exact vertex interpolant of the original polynomial. -/
public theorem readings_eq (endpoint : Barycentric) :
    endpoint.affine inspection.readings.value =
      endpoint.affine (fun vertex => spatialEval equation (box.tetrahedronVertices index vertex)) :=
  sumFin_congr (fun vertex => congrArg (fun value => endpoint.weight vertex * value)
    (inspection.readings.value_eq vertex))

/-- The affine section lies strictly between the original complementary faces. -/
public theorem affineClock_inside (saved : inspection.CrossingAt point) :
    0 < saved.affineClock ∧ saved.affineClock < 1 := by
  apply saved.fiber.affineZero_inside
  · rw [readings_eq]
    exact saved.admitted.faceSigns.affine_negative saved.fiber
  · rw [readings_eq]
    exact saved.admitted.faceSigns.affine_positive_last saved.fiber

/-- The retained signed interval is the actual original polynomial bracket at the given depth. -/
@[expose] public def rootInterval (saved : inspection.CrossingAt point) (depth : Nat) : Bounds :=
  (Bracket.latest ((saved.admitted.faceSigns.crossing point saved.mixed).refine depth)).interval

/-- The initial root bracket is the full unit interval of the same oriented fiber. -/
public theorem rootInterval_zero (saved : inspection.CrossingAt point) :
    saved.rootInterval 0 = ⟨0, 1, by decide +kernel⟩ := by
  let initial := saved.admitted.faceSigns.crossing point saved.mixed
  have unit (time : Rational) := saved.admitted.faceSigns.crossing_interval point saved.mixed time
  rw [rootInterval, Bracket.refine_latest_zero]
  change initial.interval = _
  apply TetraFiber.bounds_eq
  · exact Basic.le_antisymm _ _
      ((unit 0).mpr (by decide +kernel)).1
      ((unit initial.interval.lower).mp ⟨Basic.le_refl _, initial.interval.valid⟩).1
  · exact Basic.le_antisymm _ _
      ((unit initial.interval.upper).mp ⟨initial.interval.valid, Basic.le_refl _⟩).2
      ((unit 1).mpr (by decide +kernel)).2

/-- Refining the same original signed interval keeps its brackets nested. -/
public theorem rootInterval_refines (saved : inspection.CrossingAt point) {earlier later : Nat}
    (ordered : earlier ≤ later) : (saved.rootInterval later).Refines (saved.rootInterval earlier) :=
  Bracket.refine_latest_refines_between _ ordered

/-- Each bisection halves the actual interval width of the original clock. -/
public theorem rootInterval_width (saved : inspection.CrossingAt point) (depth : Nat) :
    (saved.rootInterval depth).width = (1 / 2 : Rational) ^ depth := by
  induction depth with
  | zero => rw [saved.rootInterval_zero, pow_zero]; decide +kernel
  | succ depth previous =>
    change (Bracket.latest ((saved.admitted.faceSigns.crossing point saved.mixed).refine
      (depth + 1))).interval.width = _
    rw [Bracket.refine_latest_succ, Bracket.bisect_width]
    change (1 / 2 : Rational) * (saved.rootInterval depth).width = _
    rw [previous, pow_succ, Fraction.Field.mul_comm]

/-- The rational representative of the polynomial zero is the actual finite bracket midpoint. -/
@[expose] public def rootClock (saved : inspection.CrossingAt point) (depth : Nat) : Rational :=
  midpoint (saved.rootInterval depth)

/-- A finite midpoint is strictly between the original complementary faces. -/
public theorem rootClock_inside (saved : inspection.CrossingAt point) (depth : Nat) :
    0 < saved.rootClock depth ∧ saved.rootClock depth < 1 := by
  have within := saved.rootInterval_refines (Nat.zero_le depth)
  rw [saved.rootInterval_zero] at within
  have widthPositive : 0 < (saved.rootInterval depth).width :=
    (saved.rootInterval_width depth).symm ▸ Arithmetic.pow_pos_direct (by decide +kernel) _
  have interior : (saved.rootInterval depth).lower < (saved.rootInterval depth).upper :=
    Arithmetic.lt_of_sub_pos_direct widthPositive
  exact ⟨within.1.trans_lt (lower_lt_midpoint _ interior), (midpoint_lt_upper _ interior).trans_le within.2⟩

/-- All later finite representatives stay within the original earlier clock width. -/
public theorem rootClock_gap (saved : inspection.CrossingAt point) {earlier later : Nat}
    (ordered : earlier ≤ later) :
    Fraction.abs (saved.rootClock later - saved.rootClock earlier) ≤ (1 / 2 : Rational) ^ earlier := by
  have within := saved.rootInterval_refines ordered
  have member : (saved.rootInterval earlier).Contains (saved.rootClock later) :=
    ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
  exact (Bounds.abs_sub_le_width member ⟨lower_le_midpoint _, midpoint_le_upper _⟩).trans_eq
    (saved.rootInterval_width earlier)

/-- The original ambient input is read at its true barycentric mass along the same fiber. -/
public abbrev time (_saved : inspection.CrossingAt point) : Rational :=
  point.mass inspection.readings.label true

/-- Move an original clock between the affine section and its retained polynomial midpoint. -/
@[expose] public def movedClock (saved : inspection.CrossingAt point) (depth : Nat) (clock : Rational) : Rational :=
  map saved.affineClock (saved.rootClock depth) clock

/-- At every retained depth the forward clock has the exact increasing affine inverse on the original segment. -/
public theorem movedClock_inverse (saved : inspection.CrossingAt point) (depth : Nat) (clock : Rational) :
    map (saved.rootClock depth) saved.affineClock (saved.movedClock depth clock) = clock :=
  reverse_map saved.affineClock_inside.1 saved.affineClock_inside.2
    (saved.rootClock_inside depth).1 (saved.rootClock_inside depth).2

/-- The forward clock moves the actual original affine zero to the actual bracket midpoint. -/
public theorem movedClock_affine (saved : inspection.CrossingAt point) (depth : Nat) :
    saved.movedClock depth saved.affineClock = saved.rootClock depth :=
  split_point saved.affineClock_inside.1

/-- The forward clock of any original interior point stays strictly within its own fiber. -/
public theorem movedClock_inside (saved : inspection.CrossingAt point) (depth : Nat) :
    0 < saved.movedClock depth saved.time ∧ saved.movedClock depth saved.time < 1 := by
  have affine := saved.affineClock_inside
  have root := saved.rootClock_inside depth
  have ends := endpoints (b := saved.rootClock depth) affine.1 affine.2
  exact ⟨ends.1.symm.trans_lt (increasing affine.1 affine.2 root.1 root.2 saved.mixed.2),
    (increasing affine.1 affine.2 root.1 root.2 saved.mixed.clock_lt_one).trans_eq ends.2⟩

/-- Move the physical point only inside its own original tetrahedral fiber. -/
@[expose] public def move (saved : inspection.CrossingAt point) (depth : Nat) : Barycentric :=
  let inside := saved.movedClock_inside depth
  saved.fiber.atTime (saved.movedClock depth saved.time) inside.1.le inside.2.le

/-- Reading the moved point recovers the genuinely transported original clock. -/
public theorem move_mass (saved : inspection.CrossingAt point) (depth : Nat) :
    (saved.move depth).mass inspection.readings.label true = saved.movedClock depth saved.time :=
  saved.fiber.atTime_mass _ (saved.movedClock_inside depth).1.le (saved.movedClock_inside depth).2.le

/-- The finite clock motion has the same dyadic modulus as the retained root brackets. -/
public theorem movedClock_gap (saved : inspection.CrossingAt point) {earlier later : Nat}
    (ordered : earlier ≤ later) (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1) :
    Fraction.abs (saved.movedClock later clock - saved.movedClock earlier clock) ≤
      (1 / 2 : Rational) ^ earlier :=
  (target_difference_le saved.affineClock_inside.1 saved.affineClock_inside.2 inside).trans
    (saved.rootClock_gap ordered)

/-- An exact polynomial zero on the original fiber belongs to every actual retained bracket. -/
public theorem rootInterval_contains_point (saved : inspection.CrossingAt point)
    (zero : spatialEval equation (point.position (box.tetrahedronVertices index)) = 0)
    (depth : Nat) : (saved.rootInterval depth).Contains saved.time := by
  have zeroAbs : Fraction.abs (0 : Rational) = 0 :=
    Bounds.Abs.abs_of_nonnegative (Basic.le_refl _)
  have small := ((congrArg Fraction.abs zero).trans zeroAbs).le
  have near := saved.admitted.crossingNear_point point saved.mixed 0 small depth
  have left : (saved.rootInterval depth).lower - 0 / saved.attempt.clockFloor =
      (saved.rootInterval depth).lower := by
    rw [Fraction.Field.zero_div_direct]
    ring1
  have right : (saved.rootInterval depth).upper + 0 / saved.attempt.clockFloor =
      (saved.rootInterval depth).upper := by
    rw [Fraction.Field.zero_div_direct]
    ring1
  exact ⟨left.symm.trans_le near.1, near.2.trans_eq right⟩

/-- The true mass of an exact interpolant zero recovers the affine clock of its own fiber. -/
public theorem time_eq_affine_of_zero (saved : inspection.CrossingAt point)
    (zero : point.affine inspection.readings.value = 0) : saved.time = saved.affineClock := by
  have read : (saved.fiber.atTime saved.time saved.mixed.2.le saved.mixed.clock_lt_one.le).affine
      inspection.readings.value = point.affine inspection.readings.value :=
    sumFin_congr (fun vertex => congrArg (fun weight => weight * inspection.readings.value vertex)
      (point.fiber_atTime_weight inspection.readings.label saved.mixed vertex))
  apply saved.fiber.affineZero_unique inspection.readings.value
  · rw [readings_eq]
    exact saved.admitted.faceSigns.affine_negative saved.fiber
  · rw [readings_eq]
    exact saved.admitted.faceSigns.affine_positive_last saved.fiber
  · exact read.trans zero

/-- An exact original affine zero moves to the actual polynomial bracket midpoint. -/
public theorem move_mass_of_zero (saved : inspection.CrossingAt point)
    (zero : point.affine inspection.readings.value = 0) (depth : Nat) :
    (saved.move depth).mass inspection.readings.label true = saved.rootClock depth := by
  rw [saved.move_mass depth, saved.time_eq_affine_of_zero zero, saved.movedClock_affine]

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt
