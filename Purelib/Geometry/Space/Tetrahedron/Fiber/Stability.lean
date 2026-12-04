module

public import Purelib.Geometry.Space.Tetrahedron.Fiber
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Rational stability of complementary-face fibers

Finite absolute differences compare the original barycentric weights.
A positive lower bound on face mass controls normalization without
taking square roots or choosing an ambient norm.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction.Order

/-- An absolute finite scalar sum is bounded by the sum of its absolute entries. -/
public theorem abs_sumFin_le {count : Nat} (values : Fin count → Rational) :
    Fraction.abs (sumFin values) ≤ sumFin (fun index => Fraction.abs (values index)) := by
  induction count with
  | zero =>
    change Fraction.abs (0 : Rational) ≤ 0
    exact (abs_of_nonnegative (Basic.le_refl _)).le
  | succ count earlier =>
    rw [sumFin_succ, sumFin_succ]
    exact (abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (earlier fun index => values index.succ))

namespace Barycentric

/-- Sum the absolute differences at the same four original weight indices. -/
public def weightDistance (left right : Barycentric) : Rational :=
  sumFin fun index => Fraction.abs (left.weight index - right.weight index)

/-- The weight distance sums the absolute differences at the original indices. -/
public theorem weightDistance_eq (left right : Barycentric) :
    left.weightDistance right = sumFin (fun index => Fraction.abs (left.weight index - right.weight index)) := (rfl)

/-- The total absolute weight difference is nonnegative. -/
public theorem weightDistance_nonnegative (left right : Barycentric) : 0 ≤ left.weightDistance right :=
  weight_sum_nonnegative _ (fun _ => Arithmetic.abs_nonneg_direct _)

/-- Each original weight difference is bounded by the total absolute weight difference. -/
public theorem weight_gap_le_distance (left right : Barycentric) (index : Fin 4) :
    Fraction.abs (left.weight index - right.weight index) ≤ left.weightDistance right :=
  weight_le_sum _ (fun _ => Arithmetic.abs_nonneg_direct _) index

/-- An affine scalar reading varies by at most the weight distance times the original value bound. -/
public theorem affine_distance (left right : Barycentric) (values : Fin 4 → Rational)
    (ceiling : Rational) (bound : ∀ index, Fraction.abs (values index) ≤ ceiling) :
    Fraction.abs (left.affine values - right.affine values) ≤ left.weightDistance right * ceiling := by
  change Fraction.abs (sumFin (fun index => left.weight index * values index) -
    sumFin (fun index => right.weight index * values index)) ≤ _
  rw [← sumFin_sub]
  calc
    _ ≤ sumFin (fun index => Fraction.abs (left.weight index * values index -
        right.weight index * values index)) := abs_sumFin_le _
    _ ≤ sumFin (fun index => Fraction.abs (left.weight index - right.weight index) * ceiling) := by
      apply sumFin_le
      intro index
      rw [← sub_mul, abs_mul_direct]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (bound index) (Arithmetic.abs_nonneg_direct _)
    _ = _ := sumFin_mul_right _ _

/-- A uniform absolute bound on the original values bounds their barycentric affine reading. -/
public theorem affine_abs_le (point : Barycentric) (values : Fin 4 → Rational)
    (ceiling : Rational) (bound : ∀ index, Fraction.abs (values index) ≤ ceiling) :
    Fraction.abs (point.affine values) ≤ ceiling := by
  calc
    _ ≤ sumFin (fun index => Fraction.abs (point.weight index * values index)) := abs_sumFin_le _
    _ ≤ sumFin (fun index => point.weight index * ceiling) := by
      apply sumFin_le
      intro index
      rw [abs_mul_direct, abs_of_nonnegative (point.nonnegative index)]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (bound index) (point.nonnegative index)
    _ = _ := by rw [sumFin_mul_right, point.total, one_mul]

/-- Removing coordinates outside an original face never increases a weight difference. -/
private theorem part_gap_le (left right : Barycentric) (labels : Fin 4 → Bool) (side : Bool) (index : Fin 4) :
    Fraction.abs (left.part labels side index - right.part labels side index) ≤
      Fraction.abs (left.weight index - right.weight index) := by
  change Fraction.abs ((if labels index = side then left.weight index else 0) -
    (if labels index = side then right.weight index else 0)) ≤ _
  by_cases selected : labels index = side
  · rw [ite_eq_left selected, ite_eq_left selected]
  · rw [ite_eq_right selected, ite_eq_right selected, sub_self, abs_of_nonnegative (Basic.le_refl (0 : Rational))]
    exact Arithmetic.abs_nonneg_direct _

/-- The variation in total face mass is paid by the original absolute weight variation. -/
public theorem mass_distance (left right : Barycentric) (labels : Fin 4 → Bool) (side : Bool) :
    Fraction.abs (left.mass labels side - right.mass labels side) ≤ left.weightDistance right := by
  change Fraction.abs (sumFin (left.part labels side) - sumFin (right.part labels side)) ≤ _
  rw [← sumFin_sub]
  exact (abs_sumFin_le _).trans (sumFin_le (left.part_gap_le right labels side))

/-- Compare two normalized points using the original part differences and their exact mass mismatch. -/
private theorem normalized_distance (left right : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (first last : Barycentric)
    (first_eq : ∀ index, first.weight index = left.part labels side index / left.mass labels side)
    (last_eq : ∀ index, last.weight index = right.part labels side index / right.mass labels side)
    {floor : Rational} (floorPositive : 0 < floor) (floorBound : floor ≤ left.mass labels side)
    (rightPositive : 0 < right.mass labels side) :
    first.weightDistance last ≤ 2 * left.weightDistance right / floor := by
  let firstMass := left.mass labels side
  let lastMass := right.mass labels side
  have firstPositive := floorPositive.trans_le floorBound
  have firstScaled (index : Fin 4) : first.weight index * firstMass = left.part labels side index := by
    rw [first_eq index]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ firstPositive.ne'
  have lastScaled (index : Fin 4) : last.weight index * lastMass = right.part labels side index := by
    rw [last_eq index]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ rightPositive.ne'
  have bound (index : Fin 4) :
      Fraction.abs (first.weight index - last.weight index) * firstMass ≤
        Fraction.abs (left.part labels side index - right.part labels side index) +
          last.weight index * Fraction.abs (lastMass - firstMass) := by
    have scaled :
        (first.weight index - last.weight index) * firstMass =
          (left.part labels side index - right.part labels side index) +
            last.weight index * (lastMass - firstMass) := by
      rw [← firstScaled index, ← lastScaled index]
      ring1
    calc
      _ = Fraction.abs ((first.weight index - last.weight index) * firstMass) := by
        rw [abs_mul_direct, abs_of_nonnegative firstPositive.le]
      _ = _ := congrArg Fraction.abs scaled
      _ ≤ Fraction.abs (left.part labels side index - right.part labels side index) +
            Fraction.abs (last.weight index * (lastMass - firstMass)) := abs_add_le_direct _ _
      _ = _ := by rw [abs_mul_direct, abs_of_nonnegative (last.nonnegative index)]
  have aggregate := sumFin_le bound
  rw [sumFin_mul_right, sumFin_add, sumFin_mul_right, last.total, one_mul] at aggregate
  have partGap : sumFin (fun index => Fraction.abs
      (left.part labels side index - right.part labels side index)) ≤ left.weightDistance right :=
    sumFin_le (left.part_gap_le right labels side)
  have massGap : Fraction.abs (lastMass - firstMass) ≤ left.weightDistance right :=
    (abs_sub_comm_direct lastMass firstMass).le.trans (left.mass_distance right labels side)
  apply (Field.le_div_iff_pos floorPositive).mpr
  calc
    first.weightDistance last * floor ≤ first.weightDistance last * firstMass :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct floorBound (first.weightDistance_nonnegative last)
    _ ≤ _ := aggregate
    _ ≤ left.weightDistance right + left.weightDistance right := Arithmetic.add_le_add_direct partGap massGap
    _ = _ := by ring1

/-- A positive common floor on the two original face masses bounds both normalized endpoint distances.

Each endpoint's total absolute weight distance costs at most twice the
original total variation divided by the mass floor. The second point
only needs positive masses, as guaranteed by its mixed witness.
-/
public theorem fiber_distance (left right : Barycentric) (labels : Fin 4 → Bool)
    (leftMixed : left.Mixed labels) (rightMixed : right.Mixed labels)
    {floor : Rational} (floorPositive : 0 < floor)
    (firstFloor : floor ≤ left.mass labels false) (lastFloor : floor ≤ left.mass labels true) :
    let first := left.fiber labels leftMixed
    let last := right.fiber labels rightMixed
    first.first.weightDistance last.first ≤ 2 * left.weightDistance right / floor ∧
      first.last.weightDistance last.last ≤ 2 * left.weightDistance right / floor :=
  ⟨left.normalized_distance right labels false _ _ (left.fiber_first_weight labels leftMixed)
    (right.fiber_first_weight labels rightMixed) floorPositive firstFloor rightMixed.1,
   left.normalized_distance right labels true _ _ (left.fiber_last_weight labels leftMixed)
    (right.fiber_last_weight labels rightMixed) floorPositive lastFloor rightMixed.2⟩

end Barycentric

namespace Fiber

variable {labels : Fin 4 → Bool}

/-- Uniform bounds on the signed original vertices bound the whole affine slope from below. -/
public theorem affine_slope_floor (fiber : Fiber labels) (values : Fin 4 → Rational)
    (firstUpper lastLower : Rational) (firstBounds : ∀ index, labels index = false → values index ≤ firstUpper)
    (lastBounds : ∀ index, labels index = true → lastLower ≤ values index) :
    lastLower - firstUpper ≤ fiber.last.affine values - fiber.first.affine values := by
  have first := sumFin_le (fun index => show
      fiber.first.weight index * values index ≤ fiber.first.weight index * firstUpper from by
    cases side : labels index with
    | false =>
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (firstBounds index side) (fiber.first.nonnegative index)
    | true => rw [fiber.first_off index side, zero_mul, zero_mul])
  rw [sumFin_mul_right, fiber.first.total, one_mul] at first
  have last := sumFin_le (fun index => show
      fiber.last.weight index * lastLower ≤ fiber.last.weight index * values index from by
    cases side : labels index with
    | false => rw [fiber.last_off index side, zero_mul, zero_mul]
    | true =>
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (lastBounds index side) (fiber.last.nonnegative index))
  rw [sumFin_mul_right, fiber.last.total, one_mul] at last
  exact Arithmetic.sub_le_sub_direct last first

/-- A convex combination retains a common absolute error bound. -/
private theorem convex_abs_le (first last time bound : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (firstBound : Fraction.abs first ≤ bound) (lastBound : Fraction.abs last ≤ bound) :
    Fraction.abs ((1 - time) * first + time * last) ≤ bound := by
  have remaining := Arithmetic.sub_nonneg_direct upper
  calc
    _ ≤ Fraction.abs ((1 - time) * first) + Fraction.abs (time * last) :=
      abs_add_le_direct _ _
    _ = (1 - time) * Fraction.abs first + time * Fraction.abs last := by
      rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative remaining, abs_of_nonnegative lower]
    _ ≤ (1 - time) * bound + time * bound :=
      Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound remaining)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound lower)
    _ = _ := by ring1

/-- The affine zero clock varies by at most the common endpoint error divided by the original slope floor.

At the second fiber's zero clock the first affine reading has only the
convexly combined endpoint error. The first affine reading's positive
slope converts this error to clock displacement.
-/
public theorem affineZero_distance (first last : Fiber labels) (values : Fin 4 → Rational)
    (firstNegative : first.first.affine values < 0) (firstPositive : 0 < first.last.affine values)
    (lastNegative : last.first.affine values < 0) (lastPositive : 0 < last.last.affine values)
    {floor budget : Rational} (floorPositive : 0 < floor)
    (floorBound : floor ≤ first.last.affine values - first.first.affine values)
    (firstBound : Fraction.abs (first.first.affine values - last.first.affine values) ≤ budget)
    (lastBound : Fraction.abs (first.last.affine values - last.last.affine values) ≤ budget) :
    Fraction.abs (first.affineZero values - last.affineZero values) ≤ budget / floor := by
  let firstClock := first.affineZero values
  let lastClock := last.affineZero values
  let firstStart := first.first.affine values
  let firstEnd := first.last.affine values
  let lastStart := last.first.affine values
  let lastEnd := last.last.affine values
  let slope := firstEnd - firstStart
  have firstZero := first.affineZero_eval values firstNegative firstPositive
  have lastZero := last.affineZero_eval values lastNegative lastPositive
  dsimp only at firstZero lastZero
  rw [atTime_affine] at firstZero lastZero
  have secondInside := last.affineZero_inside values lastNegative lastPositive
  have displacement : (firstClock - lastClock) * slope =
      (1 - lastClock) * (lastStart - firstStart) + lastClock * (lastEnd - firstEnd) := by
    calc
      _ = ((1 - firstClock) * firstStart + firstClock * firstEnd) -
          ((1 - lastClock) * firstStart + lastClock * firstEnd) := by dsimp only [slope]; ring1
      _ = ((1 - lastClock) * lastStart + lastClock * lastEnd) -
          ((1 - lastClock) * firstStart + lastClock * firstEnd) := by
        change ((1 - first.affineZero values) * first.first.affine values +
            first.affineZero values * first.last.affine values) - _ =
          ((1 - last.affineZero values) * last.first.affine values +
            last.affineZero values * last.last.affine values) - _
        rw [firstZero, lastZero]
      _ = _ := by ring1
  apply (Field.le_div_iff_pos floorPositive).mpr
  calc
    Fraction.abs (firstClock - lastClock) * floor ≤ Fraction.abs (firstClock - lastClock) * slope :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct floorBound (Arithmetic.abs_nonneg_direct _)
    _ = Fraction.abs ((firstClock - lastClock) * slope) := by
      rw [abs_mul_direct, abs_of_nonnegative (floorPositive.trans_le floorBound).le]
    _ = _ := congrArg Fraction.abs displacement
    _ ≤ _ := convex_abs_le _ _ _ budget secondInside.1.le secondInside.2.le
      ((abs_sub_comm_direct lastStart firstStart).le.trans firstBound)
      ((abs_sub_comm_direct lastEnd firstEnd).le.trans lastBound)

/-- An affine reading on two fibers changes by their endpoint error and their clock displacement.

The endpoint error is a common bound for both paired readings. The
actual span of the second fiber pays the additional clock displacement.
-/
public theorem atTime_affine_distance (first last : Fiber labels) (values : Fin 4 → Rational)
    (firstTime lastTime : Rational)
    (firstLower : 0 ≤ firstTime) (firstUpper : firstTime ≤ 1)
    (lastLower : 0 ≤ lastTime) (lastUpper : lastTime ≤ 1) {budget : Rational}
    (firstBound : Fraction.abs (first.first.affine values - last.first.affine values) ≤ budget)
    (lastBound : Fraction.abs (first.last.affine values - last.last.affine values) ≤ budget) :
    Fraction.abs ((first.atTime firstTime firstLower firstUpper).affine values -
      (last.atTime lastTime lastLower lastUpper).affine values) ≤
        budget + Fraction.abs (firstTime - lastTime) *
          Fraction.abs (last.last.affine values - last.first.affine values) := by
  let a := first.first.affine values
  let b := first.last.affine values
  let c := last.first.affine values
  let d := last.last.affine values
  have split : ((1 - firstTime) * a + firstTime * b) - ((1 - lastTime) * c + lastTime * d) =
      ((1 - firstTime) * (a - c) + firstTime * (b - d)) + (firstTime - lastTime) * (d - c) := by ring1
  rw [atTime_affine, atTime_affine, split]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (convex_abs_le _ _ _ budget firstLower firstUpper firstBound lastBound) (abs_mul_direct _ _).le)

end Fiber

end Purelib.Geometry.Space.Tetrahedron
