module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse.Modulus
import Purelib.Data.Rat.Interval.SplitTransport.Variation.Parameters
-- The forward and backward affine readings reduce the same original fiber evaluations.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Endpoint-linear comparison of original tetrahedral fiber motions -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.SplitTransport
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {inspection : Inspection equation box index} {firstPoint lastPoint : Barycentric}

/-- The original affine-face ranges give a positive floor for the affine split's wall distances. -/
public theorem affineMassFloor_zero_pos (saved : inspection.CrossingAt firstPoint) :
    0 < saved.attempt.affineMassFloor 0 := by
  have negative := Arithmetic.neg_lt_neg_direct saved.admitted.negative
  rw [neg_zero] at negative
  exact saved.attempt.affineMassFloor_pos saved.admitted (Basic.lt_min negative saved.admitted.positive)

/-- Both affine split wall distances cover the original affine mass floor at zero residual. -/
public theorem affineClock_room (saved : inspection.CrossingAt firstPoint) :
    saved.attempt.affineMassFloor 0 ≤ saved.affineClock ∧
      saved.attempt.affineMassFloor 0 ≤ 1 - saved.affineClock := by
  let time := saved.affineClock
  let inside := saved.affineClock_inside
  let atRoot := saved.fiber.atTime time inside.1.le inside.2.le
  have negative : saved.fiber.first.affine inspection.readings.value < 0 := by
    rw [readings_eq]
    exact saved.admitted.faceSigns.affine_negative saved.fiber
  have positive : 0 < saved.fiber.last.affine inspection.readings.value := by
    rw [readings_eq]
    exact saved.admitted.faceSigns.affine_positive_last saved.fiber
  have read : atRoot.affine inspection.readings.value = 0 :=
    saved.fiber.affineZero_eval _ negative positive
  have small : Fraction.abs (atRoot.affine inspection.readings.value) ≤ 0 := by
    rw [read, show Fraction.abs (0 : Rational) = 0 by decide +kernel]
  have floor := saved.attempt.affineMassFloor_le saved.admitted atRoot
    (saved.fiber.atTime_mixed inside.1 inside.2) 0 small
  have first : atRoot.mass inspection.readings.label false = 1 - time :=
    saved.fiber.atTime_mass_first time inside.1.le inside.2.le
  have last : atRoot.mass inspection.readings.label true = time :=
    saved.fiber.atTime_mass time inside.1.le inside.2.le
  exact ⟨floor.2.trans_eq last, floor.1.trans_eq first⟩

/-- The actual input affine reading is the same combination of both original normalized endpoints. -/
private theorem original_affine (saved : inspection.CrossingAt firstPoint) (values : Fin 4 → Rational) :
    firstPoint.affine values =
      (1 - saved.time) * saved.fiber.first.affine values + saved.time * saved.fiber.last.affine values := by
  let fiber := saved.fiber
  let lower := saved.mixed.2.le
  let upper := saved.mixed.clock_lt_one.le
  have reading : (fiber.atTime saved.time lower upper).affine values = firstPoint.affine values :=
    sumFin_congr (fun vertex => congrArg (fun weight => weight * values vertex)
      (firstPoint.fiber_atTime_weight inspection.readings.label saved.mixed vertex))
  exact reading.symm.trans (fiber.atTime_affine saved.time lower upper values)

/-- Two differences are separated by the sum of their paired absolute gaps. -/
private theorem abs_difference_gap (first₀ first₁ last₀ last₁ : Rational) :
    Fraction.abs ((first₀ - first₁) - (last₀ - last₁)) ≤
      Fraction.abs (first₀ - last₀) + Fraction.abs (first₁ - last₁) := by
  calc
    _ = Fraction.abs ((first₀ - last₀) + -(first₁ - last₁)) := congrArg Fraction.abs (by ring1)
    _ ≤ _ := (Bounds.Abs.abs_add_le_direct _ _).trans_eq (by rw [Bounds.Abs.abs_neg_direct])

/-- A uniform split comparison controls the actual difference of two affine fiber readings.

The first sample's distance to the nearer complementary face multiplies
both endpoint gaps and both split gaps. This weight is available before
normalization of the endpoint coordinates.
-/
private theorem affine_motion_gap (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (values : Fin 4 → Rational)
    {floor a₁ a₂ b₁ b₂ : Rational} (positive : 0 < floor)
    (firstSource : floor ≤ a₁ ∧ floor ≤ 1 - a₁) (lastSource : floor ≤ a₂ ∧ floor ≤ 1 - a₂)
    (firstTarget : floor ≤ b₁ ∧ floor ≤ 1 - b₁) (lastTarget : floor ≤ b₂ ∧ floor ≤ 1 - b₂) :
    let wall := min first.time (1 - first.time)
    let p := map a₁ b₁ first.time
    let q := map a₂ b₂ last.time
    let u₁ := first.fiber.first.affine values
    let v₁ := first.fiber.last.affine values
    let u₂ := last.fiber.first.affine values
    let v₂ := last.fiber.last.affine values
    let timeGap := Fraction.abs (first.time - last.time)
    Fraction.abs (((1 - p) * u₁ + p * v₁) - ((1 - q) * u₂ + q * v₂)) ≤
      Fraction.abs (firstPoint.affine values - lastPoint.affine values) +
        wall / floor * (Fraction.abs (v₁ - v₂) + Fraction.abs (u₁ - u₂)) +
        (wall * Fraction.abs (a₁ - a₂) / floor ^ 3 + wall * Fraction.abs (b₁ - b₂) / floor +
          timeGap / floor + timeGap) * Fraction.abs (v₂ - u₂) := by
  let wall := min first.time (1 - first.time)
  let p := map a₁ b₁ first.time
  let q := map a₂ b₂ last.time
  let u₁ := first.fiber.first.affine values
  let v₁ := first.fiber.last.affine values
  let u₂ := last.fiber.first.affine values
  let v₂ := last.fiber.last.affine values
  let timeGap := Fraction.abs (first.time - last.time)
  let between := wall * Fraction.abs (a₁ - a₂) / floor ^ 3 + wall * Fraction.abs (b₁ - b₂) / floor + timeGap / floor
  let shift1 := p - first.time
  let shift2 := q - last.time
  let base := firstPoint.affine values - lastPoint.affine values
  let delta := shift1 * ((v₁ - u₁) - (v₂ - u₂))
  let tail := (shift1 - shift2) * (v₂ - u₂)
  have firstInside : 0 ≤ first.time ∧ first.time ≤ 1 := ⟨first.mixed.2.le, first.mixed.clock_lt_one.le⟩
  have drift : Fraction.abs shift1 ≤ wall / floor :=
    (Field.le_div_iff_pos positive).mpr (displacement_mul_floor positive firstSource
      (positive.trans_le firstTarget.1)
      (Arithmetic.lt_of_sub_pos_direct (positive.trans_le firstTarget.2)) firstInside)
  have clockGap : Fraction.abs (p - q) ≤ between :=
    gap_le_of_parameters positive firstSource lastSource firstTarget lastTarget firstInside
  have shiftGap : Fraction.abs (shift1 - shift2) ≤ between + timeGap :=
    (abs_difference_gap p first.time q last.time).trans
      (Arithmetic.add_le_add_direct clockGap (Basic.le_refl _))
  have affine₁ := first.original_affine values
  have affine₂ := last.original_affine values
  have difference :
      ((1 - p) * u₁ + p * v₁) - ((1 - q) * u₂ + q * v₂) = base + delta + tail := by
    unfold base delta tail shift1 shift2
    rw [affine₁, affine₂]
    change _ = ((1 - first.time) * u₁ + first.time * v₁ -
      ((1 - last.time) * u₂ + last.time * v₂)) + _ + _
    ring1
  have paidDelta : Fraction.abs delta ≤ wall / floor * (Fraction.abs (v₁ - v₂) + Fraction.abs (u₁ - u₂)) := by
    unfold delta
    rw [Bounds.Abs.abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct drift (abs_difference_gap v₁ u₁ v₂ u₂)
      (Arithmetic.abs_nonneg_direct _) ((Arithmetic.abs_nonneg_direct _).trans drift)
  have paidTail : Fraction.abs tail ≤ (between + timeGap) * Fraction.abs (v₂ - u₂) := by
    unfold tail
    rw [Bounds.Abs.abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct shiftGap (Arithmetic.abs_nonneg_direct _)
  dsimp only
  rw [difference]
  exact (Bounds.Abs.abs_add_le_direct (base + delta) tail).trans (Arithmetic.add_le_add_direct
    ((Bounds.Abs.abs_add_le_direct base delta).trans (Arithmetic.add_le_add_direct (Basic.le_refl _) paidDelta))
    paidTail)

/-- The forward motions of two actual mixed points obey the endpoint-linear comparison. -/
public theorem move_affine_distance (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (values : Fin 4 → Rational) (firstDepth lastDepth : Nat)
    {floor : Rational} (positive : 0 < floor)
    (firstAffine : floor ≤ first.affineClock ∧ floor ≤ 1 - first.affineClock)
    (lastAffine : floor ≤ last.affineClock ∧ floor ≤ 1 - last.affineClock)
    (firstRoot : floor ≤ first.rootClock firstDepth ∧ floor ≤ 1 - first.rootClock firstDepth)
    (lastRoot : floor ≤ last.rootClock lastDepth ∧ floor ≤ 1 - last.rootClock lastDepth) :
    let wall := min first.time (1 - first.time)
    let u₁ := first.fiber.first.affine values
    let v₁ := first.fiber.last.affine values
    let u₂ := last.fiber.first.affine values
    let v₂ := last.fiber.last.affine values
    let timeGap := Fraction.abs (first.time - last.time)
    Fraction.abs ((first.move firstDepth).affine values - (last.move lastDepth).affine values) ≤
      Fraction.abs (firstPoint.affine values - lastPoint.affine values) +
        wall / floor * (Fraction.abs (v₁ - v₂) + Fraction.abs (u₁ - u₂)) +
        (wall * Fraction.abs (first.affineClock - last.affineClock) / floor ^ 3 +
          wall * Fraction.abs (first.rootClock firstDepth - last.rootClock lastDepth) / floor +
          timeGap / floor + timeGap) * Fraction.abs (v₂ - u₂) := by
  dsimp only
  unfold move
  rw [first.fiber.atTime_affine, last.fiber.atTime_affine]
  exact affine_motion_gap first last values positive firstAffine lastAffine firstRoot lastRoot

/-- The inverse motions obey the same comparison with the original roles of the splits exchanged. -/
public theorem unmove_affine_distance (first : inspection.CrossingAt firstPoint)
    (last : inspection.CrossingAt lastPoint) (values : Fin 4 → Rational) (firstDepth lastDepth : Nat)
    {floor : Rational} (positive : 0 < floor)
    (firstAffine : floor ≤ first.affineClock ∧ floor ≤ 1 - first.affineClock)
    (lastAffine : floor ≤ last.affineClock ∧ floor ≤ 1 - last.affineClock)
    (firstRoot : floor ≤ first.rootClock firstDepth ∧ floor ≤ 1 - first.rootClock firstDepth)
    (lastRoot : floor ≤ last.rootClock lastDepth ∧ floor ≤ 1 - last.rootClock lastDepth) :
    let wall := min first.time (1 - first.time)
    let u₁ := first.fiber.first.affine values
    let v₁ := first.fiber.last.affine values
    let u₂ := last.fiber.first.affine values
    let v₂ := last.fiber.last.affine values
    let timeGap := Fraction.abs (first.time - last.time)
    Fraction.abs ((first.unmove firstDepth).affine values - (last.unmove lastDepth).affine values) ≤
      Fraction.abs (firstPoint.affine values - lastPoint.affine values) +
        wall / floor * (Fraction.abs (v₁ - v₂) + Fraction.abs (u₁ - u₂)) +
        (wall * Fraction.abs (first.rootClock firstDepth - last.rootClock lastDepth) / floor ^ 3 +
          wall * Fraction.abs (first.affineClock - last.affineClock) / floor +
          timeGap / floor + timeGap) * Fraction.abs (v₂ - u₂) := by
  dsimp only
  unfold unmove
  rw [first.fiber.atTime_affine, last.fiber.atTime_affine]
  exact affine_motion_gap first last values positive firstRoot lastRoot firstAffine lastAffine

/-- Both actual motions vanish linearly at the two fixed complementary faces. -/
public theorem affine_motion_wall_gap (saved : inspection.CrossingAt firstPoint)
    (values : Fin 4 → Rational) (depth : Nat) {floor : Rational} (positive : 0 < floor)
    (affineRoom : floor ≤ saved.affineClock ∧ floor ≤ 1 - saved.affineClock)
    (rootRoom : floor ≤ saved.rootClock depth ∧ floor ≤ 1 - saved.rootClock depth) :
    let near := min saved.time (1 - saved.time)
    let span := Fraction.abs (saved.fiber.last.affine values - saved.fiber.first.affine values)
    Fraction.abs ((saved.move depth).affine values - firstPoint.affine values) ≤ near / floor * span ∧
      Fraction.abs ((saved.unmove depth).affine values - firstPoint.affine values) ≤ near / floor * span := by
  let near := min saved.time (1 - saved.time)
  let u := saved.fiber.first.affine values
  let v := saved.fiber.last.affine values
  let span := Fraction.abs (v - u)
  let time := saved.time
  have original := saved.original_affine values
  have inUnit : 0 ≤ time ∧ time ≤ 1 := ⟨saved.mixed.2.le, saved.mixed.clock_lt_one.le⟩
  have forward : Fraction.abs (saved.movedClock depth time - time) ≤ near / floor :=
    (Field.le_div_iff_pos positive).mpr (displacement_mul_floor positive affineRoom
      (saved.rootClock_inside depth).1 (saved.rootClock_inside depth).2 inUnit)
  have reverse : Fraction.abs (saved.unmovedClock depth time - time) ≤ near / floor :=
    (Field.le_div_iff_pos positive).mpr (displacement_mul_floor positive rootRoom
      saved.affineClock_inside.1 saved.affineClock_inside.2 inUnit)
  have pay (clock : Rational) (allowance : Fraction.abs (clock - time) ≤ near / floor) :
      Fraction.abs ((1 - clock) * u + clock * v - firstPoint.affine values) ≤ near / floor * span := by
    rw [original]
    change Fraction.abs ((1 - clock) * u + clock * v - ((1 - time) * u + time * v)) ≤ _
    rw [show (1 - clock) * u + clock * v - ((1 - time) * u + time * v) = (clock - time) * (v - u) by ring1,
      Bounds.Abs.abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct allowance (Arithmetic.abs_nonneg_direct _)
  constructor
  · unfold move
    rw [saved.fiber.atTime_affine]
    exact pay _ forward
  · unfold unmove
    rw [saved.fiber.atTime_affine]
    exact pay _ reverse

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt
