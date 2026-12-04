module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Equation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock.Stability
-- Use the original endpoint secant cost with its exact three-axis expansion.
-- Compare the actual original midpoint with the padded bounds of its signed bracket.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Comparing retained root midpoints across original tetrahedral fibers -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open MixedAttempt.Admitted (endpointSecantCost)
open Interval (Bounds)
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {inspection : Inspection equation box index} {firstPoint lastPoint : Barycentric}

/-- Padding the endpoints of a bracket pays distance to any point of the same bracket. -/
private theorem padded_gap {interval : Bounds} {point target padding : Rational}
    (near : interval.lower - padding ≤ point ∧ point ≤ interval.upper + padding)
    (inside : interval.Contains target) :
    Fraction.abs (point - target) ≤ interval.width + padding := by
  have first : point - target ≤ interval.upper + padding - interval.lower :=
    Arithmetic.sub_le_sub_direct near.2 inside.1
  have last : target - point ≤ interval.upper - (interval.lower - padding) :=
    Arithmetic.sub_le_sub_direct inside.2 near.1
  change max (point - target) (-(point - target)) ≤ (interval.upper - interval.lower) + padding
  rw [show -(point - target) = target - point by ring1]
  exact Basic.max_le (first.trans_eq (by ring1)) (last.trans_eq (by ring1))

/-- Same-clock polynomial readings vary linearly with the original normalized endpoint weight gaps. -/
private theorem restriction_gap (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) {clock motion : Rational} (inUnit : 0 ≤ clock ∧ clock ≤ 1)
    (nearFirst : first.fiber.first.weightDistance last.fiber.first ≤ motion)
    (nearLast : first.fiber.last.weightDistance last.fiber.last ≤ motion) :
    let vertices := box.tetrahedronVertices index
    Fraction.abs (last.fiber.restrict vertices (spatialEval equation) clock -
      first.fiber.restrict vertices (spatialEval equation) clock) ≤ motion * (endpointSecantCost first.attempt) := by
  let vertices := box.tetrahedronVertices index
  let p := first.fiber.atTime clock inUnit.1 inUnit.2
  let q := last.fiber.atTime clock inUnit.1 inUnit.2
  let coordinates := fun (point : Barycentric) axis => point.affine (box.tetrahedronCoordinate index axis)
  have positions (axis : Fin 3) :
      Fraction.abs (coordinates q axis - coordinates p axis) ≤ motion * (box.axis axis).magnitude := by
    let values := box.tetrahedronCoordinate index axis
    let cap := (box.axis axis).magnitude
    have corner (vertex : Fin 4) : Fraction.abs (values vertex) ≤ cap :=
      (box.axis axis).abs_le_magnitude (box.tetrahedronCoordinate_contains index axis vertex)
    have early := (first.fiber.first.affine_distance last.fiber.first values cap corner).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct nearFirst (box.axis axis).magnitude_nonneg)
    have late := (first.fiber.last.affine_distance last.fiber.last values cap corner).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct nearLast (box.axis axis).magnitude_nonneg)
    have same := first.fiber.atTime_affine_distance last.fiber values clock clock
      inUnit.1 inUnit.2 inUnit.1 inUnit.2 early late
    rw [sub_self, Bounds.Abs.abs_of_nonnegative (Basic.le_refl (0 : Rational)), zero_mul, add_zero] at same
    exact (Bounds.Abs.abs_sub_comm_direct _ _).trans_le same
  have readPhysical (point : Barycentric) :
      spatialEval equation (point.position vertices) = equation.eval (coordinates point) :=
    (congrArg (spatialEval equation) (box.tetrahedron_position_eq index point)).trans
      (spatialEval_coordinates equation (coordinates point))
  have source := (first.fiber.restrict_atTime vertices (spatialEval equation) clock inUnit.1 inUnit.2).trans
    (readPhysical p)
  have target := (last.fiber.restrict_atTime vertices (spatialEval equation) clock inUnit.1 inUnit.2).trans
    (readPhysical q)
  have gap := first.attempt.secants.abs_eval_sub_le (box.tetrahedron_contains index p)
    (box.tetrahedron_contains index q)
  have paid (axis : Fin 3) :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (positions axis)
      (first.attempt.secants axis).range.magnitude_nonneg
  dsimp only
  rw [source, target]
  exact gap.trans ((Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (paid 0) (paid 1)) (paid 2)).trans_eq
    (by unfold endpointSecantCost SecantRanges.coordinatePairing; ring1))

/-- The retained root clock gap is linear in the original normalized endpoint distances, with the two dyadic errors. -/
public theorem rootClock_pair_gap (first : inspection.CrossingAt firstPoint) (last : inspection.CrossingAt lastPoint)
    (firstDepth lastDepth : Nat) {motion : Rational}
    (nearFirst : first.fiber.first.weightDistance last.fiber.first ≤ motion)
    (nearLast : first.fiber.last.weightDistance last.fiber.last ≤ motion) :
    Fraction.abs (first.rootClock firstDepth - last.rootClock lastDepth) ≤
      (1 / 2 : Rational) ^ lastDepth +
        ((1 / 2 : Rational) ^ firstDepth * first.attempt.slopeMagnitude +
          motion * (endpointSecantCost first.attempt)) / last.attempt.clockFloor := by
  let epsilon := (1 / 2 : Rational) ^ firstDepth * first.attempt.slopeMagnitude +
    motion * (endpointSecantCost first.attempt)
  let time := first.rootClock firstDepth
  let vertices := box.tetrahedronVertices index
  let p := first.fiber.restrict vertices (spatialEval equation) time
  let q := last.fiber.restrict vertices (spatialEval equation) time
  have interior := first.rootClock_inside firstDepth
  have inUnit : 0 ≤ time ∧ time ≤ 1 := ⟨interior.1.le, interior.2.le⟩
  have gap : Fraction.abs (q - p) ≤ motion * (endpointSecantCost first.attempt) :=
    restriction_gap first last inUnit nearFirst nearLast
  have small : Fraction.abs q ≤ epsilon := by
    calc
      _ = Fraction.abs (p + (q - p)) := congrArg Fraction.abs (by ring1)
      _ ≤ _ := (Bounds.Abs.abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_direct (first.rootClock_residual_le firstDepth) gap)
  have lower := Arithmetic.neg_le_neg_direct ((Basic.le_max_right q (-q)).trans small)
  rw [neg_neg] at lower
  have near : (last.rootInterval lastDepth).lower - epsilon / last.attempt.clockFloor ≤ time ∧
      time ≤ (last.rootInterval lastDepth).upper + epsilon / last.attempt.clockFloor :=
    last.admitted.crossingNear lastPoint last.mixed time inUnit epsilon
      ((Arithmetic.abs_nonneg_direct q).trans small) ⟨lower, (Basic.le_max_left q (-q)).trans small⟩ lastDepth
  have atMid : (last.rootInterval lastDepth).Contains (last.rootClock lastDepth) :=
    ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  exact (padded_gap near atMid).trans_eq (by rw [last.rootInterval_width lastDepth])

/-- The actual smaller face mass is an admissible normalization floor for both endpoint gaps. -/
private theorem endpoints_near_wall (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) :
    let wall := min first.time (1 - first.time)
    first.fiber.first.weightDistance last.fiber.first ≤ 2 * firstPoint.weightDistance lastPoint / wall ∧
      first.fiber.last.weightDistance last.fiber.last ≤ 2 * firstPoint.weightDistance lastPoint / wall := by
  let wall := min first.time (1 - first.time)
  have positive : 0 < wall := Basic.lt_min first.mixed.2 (Arithmetic.sub_pos_direct first.mixed.clock_lt_one)
  have falseMass : firstPoint.mass inspection.readings.label false = 1 - first.time := by
    calc
      _ = (firstPoint.mass inspection.readings.label false + first.time) - first.time := by ring1
      _ = _ := congrArg (fun total : Rational => total - first.time) (firstPoint.mass_add inspection.readings.label)
  have falseFloor : wall ≤ firstPoint.mass inspection.readings.label false :=
    (Basic.min_le_right _ _).trans_eq falseMass.symm
  exact firstPoint.fiber_distance lastPoint inspection.readings.label first.mixed last.mixed
    positive falseFloor (Basic.min_le_left _ _)

/-- Multiplying each endpoint reading's variation by the smaller original mass cancels its normalization. -/
public theorem affineEndpoint_weighted_gap (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (values : Fin 4 → Rational) {cap : Rational}
    (nonnegative : 0 ≤ cap) (bound : ∀ slot, Fraction.abs (values slot) ≤ cap) :
    let wall := min first.time (1 - first.time)
    let allowance := 2 * firstPoint.weightDistance lastPoint * cap
    Fraction.abs (first.fiber.first.affine values - last.fiber.first.affine values) * wall ≤ allowance ∧
      Fraction.abs (first.fiber.last.affine values - last.fiber.last.affine values) * wall ≤ allowance := by
  let wall := min first.time (1 - first.time)
  let scale := 2 * firstPoint.weightDistance lastPoint
  have positive : 0 < wall := Basic.lt_min first.mixed.2 (Arithmetic.sub_pos_direct first.mixed.clock_lt_one)
  have pay := endpoints_near_wall first last
  have transfer (p q : Barycentric) (distance : p.weightDistance q ≤ scale / wall) :
      Fraction.abs (p.affine values - q.affine values) * wall ≤ scale * cap := by
    have raw := (p.affine_distance q values cap bound).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct distance nonnegative)
    calc
      _ ≤ (scale / wall * cap) * wall := Arithmetic.mul_le_mul_of_nonneg_right_direct raw positive.le
      _ = (scale / wall * wall) * cap := by ring1
      _ = _ := congrArg (fun result => result * cap) (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')
  exact ⟨transfer first.fiber.first last.fiber.first pay.1, transfer first.fiber.last last.fiber.last pay.2⟩

/-- The original affine split variation is linear in the actual input weights after paying the wall mass.

The same retained signed affine face bounds give a positive lower span
of twice the original cell clearance. The factor on the left cancels
the inverse normalization for both paired endpoint readings.
-/
public theorem affineClock_weighted_gap (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) {cap : Rational} (nonnegative : 0 ≤ cap)
    (bound : ∀ slot, Fraction.abs (inspection.readings.value slot) ≤ cap) :
    let wall := min first.time (1 - first.time)
    Fraction.abs (first.affineClock - last.affineClock) * wall ≤
      (2 * firstPoint.weightDistance lastPoint * cap) / (2 * inspection.clearance) := by
  let values := inspection.readings.value
  let wall := min first.time (1 - first.time)
  let scale := 2 * firstPoint.weightDistance lastPoint
  let movement := scale / wall
  have wallPositive : 0 < wall := Basic.lt_min first.mixed.2 (Arithmetic.sub_pos_direct first.mixed.clock_lt_one)
  have ready : inspection.Resolved := by
    rw [first.original]
    exact first.admitted
  have margin := inspection.clearance_pos ready
  have denominator := Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) margin
  have neg := Arithmetic.neg_lt_neg_direct margin
  rw [neg_zero] at neg
  have earlier := first.affineEndpoint_clearance
  have later := last.affineEndpoint_clearance
  have span : 2 * inspection.clearance ≤ first.fiber.last.affine values - first.fiber.first.affine values :=
    (show 2 * inspection.clearance = inspection.clearance - -inspection.clearance by ring1).trans_le
      (Arithmetic.sub_le_sub_direct earlier.2 earlier.1)
  have old := endpoints_near_wall first last
  have firstError := (first.fiber.first.affine_distance last.fiber.first values cap bound).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct old.1 nonnegative)
  have lastError := (first.fiber.last.affine_distance last.fiber.last values cap bound).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct old.2 nonnegative)
  have paid := first.fiber.affineZero_distance last.fiber values
    (earlier.1.trans_lt neg) (margin.trans_le earlier.2)
    (later.1.trans_lt neg) (margin.trans_le later.2)
    denominator span firstError lastError
  change Fraction.abs (first.affineClock - last.affineClock) * wall ≤ _
  calc
    _ ≤ (movement * cap / (2 * inspection.clearance)) * wall :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct paid wallPositive.le
    _ = (movement * wall) * cap / (2 * inspection.clearance) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := congrArg (fun result => result * cap / (2 * inspection.clearance))
      (Fraction.Field.div_mul_cancel_of_ne scale wall wallPositive.ne')

/-- The nearer original face mass cancels the inverse normalization in the root midpoint comparison. -/
public theorem rootClock_weighted_gap (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (firstDepth lastDepth : Nat) :
    let wall := min first.time (1 - first.time)
    Fraction.abs (first.rootClock firstDepth - last.rootClock lastDepth) * wall ≤
      (1 / 2 : Rational) ^ lastDepth * wall +
        (((1 / 2 : Rational) ^ firstDepth * first.attempt.slopeMagnitude) * wall +
          2 * firstPoint.weightDistance lastPoint * (endpointSecantCost first.attempt)) / last.attempt.clockFloor := by
  let wall := min first.time (1 - first.time)
  let scale := 2 * firstPoint.weightDistance lastPoint
  let motion := scale / wall
  have wallPositive : 0 < wall := Basic.lt_min first.mixed.2 (Arithmetic.sub_pos_direct first.mixed.clock_lt_one)
  have endpoints := endpoints_near_wall first last
  have bounded := first.rootClock_pair_gap last firstDepth lastDepth endpoints.1 endpoints.2
  apply (Arithmetic.mul_le_mul_of_nonneg_right_direct bounded wallPositive.le).trans_eq
  let early := (1 / 2 : Rational) ^ firstDepth * first.attempt.slopeMagnitude
  let late := (1 / 2 : Rational) ^ lastDepth
  let cost := (endpointSecantCost first.attempt)
  let floor := last.attempt.clockFloor
  have scalePays : motion * wall = scale :=
    Fraction.Field.div_mul_cancel_of_ne _ _ wallPositive.ne'
  change (late + (early + motion * cost) / floor) * wall =
    late * wall + (early * wall + scale * cost) / floor
  calc
    _ = late * wall + (early * wall + (motion * wall) * cost) / floor := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [scalePays]

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt
