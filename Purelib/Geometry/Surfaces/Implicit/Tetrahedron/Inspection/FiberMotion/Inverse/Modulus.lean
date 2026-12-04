module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse
-- Use the actual inverse split transport for its closed-interval membership law.
-- Read the original bisection midpoint and its retained signed endpoints.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion
import Purelib.Data.Rat.Interval.SplitTransport.Variation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A depth-uniform modulus for reversing the original finite fiber motion -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (Bracket)
open Interval.SplitTransport
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {inspection : Inspection equation box index} {point : Barycentric}

/-- The original mixed case reads the two exact retained face margins. -/
private theorem clearance_eq (saved : inspection.CrossingAt point) :
    inspection.clearance = min (-saved.attempt.firstRange.range.upper) saved.attempt.lastRange.range.lower :=
  (congrArg Inspection.clearance saved.original).trans (Inspection.clearance_mixed _ _)

/-- Both endpoints of an original normalized fiber read the existing signed face clearance. -/
private theorem endpoint_clearance (saved : inspection.CrossingAt point) :
    let read := saved.fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)
    read 0 ≤ -inspection.clearance ∧ inspection.clearance ≤ read 1 := by
  have first := saved.attempt.firstRange.contains saved.fiber.first
    (fun vertex outside => saved.fiber.first_off vertex (complementaryLabel outside))
  have last := saved.attempt.lastRange.contains saved.fiber.last
    (fun vertex outside => saved.fiber.last_off vertex (complementaryLabel outside))
  dsimp only
  rw [saved.clearance_eq, saved.fiber.restrict_zero, saved.fiber.restrict_one]
  have left := Arithmetic.neg_le_neg_direct (Basic.min_le_left
    (-saved.attempt.firstRange.range.upper) saved.attempt.lastRange.range.lower)
  rw [neg_neg] at left
  exact ⟨first.2.trans left, (Basic.min_le_right _ _).trans last.1⟩

/-- The original admitted signed faces give a strictly positive clearance. -/
private theorem clearance_pos (saved : inspection.CrossingAt point) : 0 < inspection.clearance := by
  rw [saved.clearance_eq]
  have negative := Arithmetic.neg_lt_neg_direct saved.admitted.negative
  rw [neg_zero] at negative
  exact Basic.lt_min negative saved.admitted.positive

/-- The actual original fiber secant ceiling is positive because its two face signs differ. -/
private theorem ceiling_pos (saved : inspection.CrossingAt point) : 0 < saved.attempt.slopeMagnitude := by
  let read := saved.fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)
  have ends := saved.endpoint_clearance
  have positive := saved.clearance_pos
  have neg := Arithmetic.neg_lt_neg_direct positive
  rw [neg_zero] at neg
  have signed : read 0 < read 1 := (ends.1.trans_lt neg).trans (positive.trans_le ends.2)
  have paid := saved.attempt.restrict_abs_sub_le saved.fiber (first := (0 : Rational)) (last := (1 : Rational))
    (by decide +kernel) (by decide +kernel)
  rw [show Fraction.abs ((1 : Rational) - 0) = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact ((Arithmetic.sub_pos_direct signed).trans_le (Basic.le_max_left _ _)).trans_le paid

/-- A fixed proportion of the original face clearance bounds both midpoint-to-wall distances.

The original secant ceiling converts the retained face value clearance
to clock distance. Dividing by two accounts for taking the finite bracket
midpoint even while one retained endpoint remains on an original face.
-/
@[expose] public def rootMargin (saved : inspection.CrossingAt point) : Rational :=
  inspection.clearance / (2 * saved.attempt.slopeMagnitude)

/-- Every admitted original mixed cell computes a strictly positive inverse floor. -/
public theorem rootMargin_pos (saved : inspection.CrossingAt point) : 0 < saved.rootMargin :=
  Field.div_pos_direct saved.clearance_pos
    (Arithmetic.mul_pos_direct (by decide +kernel) saved.ceiling_pos)

/-- Both wall distances of every original finite midpoint pay the same computed positive floor. -/
public theorem rootMargin_bounds (saved : inspection.CrossingAt point) (depth : Nat) :
    saved.rootMargin ≤ saved.rootClock depth ∧ saved.rootMargin ≤ 1 - saved.rootClock depth := by
  let span := saved.rootInterval depth
  let read := saved.fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)
  let bracket := Bracket.latest ((saved.admitted.faceSigns.crossing point saved.mixed).refine depth)
  let ceiling := saved.attempt.slopeMagnitude
  have ends := saved.endpoint_clearance
  have nested := saved.rootInterval_refines (Nat.zero_le depth)
  rw [saved.rootInterval_zero] at nested
  have lo : 0 ≤ span.lower ∧ span.lower ≤ 1 := ⟨nested.1, span.valid.trans nested.2⟩
  have hi : 0 ≤ span.upper ∧ span.upper ≤ 1 := ⟨nested.1.trans span.valid, nested.2⟩
  have crossingLower : read span.lower ≤ 0 := bracket.lower_eq.symm.trans_le bracket.below
  have crossingUpper : 0 ≤ read span.upper := bracket.above.trans_eq bracket.upper_eq
  have upperTravel : inspection.clearance ≤ span.upper * ceiling := by
    have bound := saved.attempt.restrict_abs_sub_le saved.fiber (first := (0 : Rational)) (by decide +kernel) hi
    have half : Fraction.abs (span.upper - 0) = span.upper := by
      rw [show span.upper - 0 = span.upper by ring1, Bounds.Abs.abs_of_nonnegative hi.1]
    calc
      _ = 0 - -inspection.clearance := by ring1
      _ ≤ read span.upper - read 0 := Arithmetic.sub_le_sub_direct crossingUpper ends.1
      _ ≤ Fraction.abs (read span.upper - read 0) := Basic.le_max_left _ _
      _ ≤ _ := bound.trans_eq (congrArg (fun value => value * ceiling) half)
  have lowerTravel : inspection.clearance ≤ (1 - span.lower) * ceiling := by
    have bound := saved.attempt.restrict_abs_sub_le saved.fiber (last := (1 : Rational)) lo (by decide +kernel)
    have half := Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct lo.2)
    calc
      _ = inspection.clearance - 0 := by ring1
      _ ≤ read 1 - read span.lower := Arithmetic.sub_le_sub_direct ends.2 crossingLower
      _ ≤ Fraction.abs (read 1 - read span.lower) := Basic.le_max_left _ _
      _ ≤ _ := bound.trans_eq (congrArg (fun value => value * ceiling) half)
  have twice : 2 * saved.rootClock depth = span.lower + span.upper := by
    change 2 * ((span.lower + span.upper) / 2) = _
    rw [Fraction.Field.mul_comm 2, Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide +kernel)]
  have start : span.upper ≤ 2 * saved.rootClock depth := by
    rw [twice]
    exact (show span.upper = 0 + span.upper by ring1).trans_le
      (Arithmetic.add_le_add_right_direct lo.1 span.upper)
  have finish : 1 - span.lower ≤ 2 * (1 - saved.rootClock depth) := by
    have nonnegative := Arithmetic.sub_nonneg_direct hi.2
    calc
      _ = (1 - span.lower) + 0 := by ring1
      _ ≤ (1 - span.lower) + (1 - span.upper) :=
        Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative
      _ = 2 - (span.lower + span.upper) := by ring1
      _ = 2 - 2 * saved.rootClock depth := congrArg (fun value => 2 - value) twice.symm
      _ = _ := by ring1
  have denominator := Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) saved.ceiling_pos
  constructor
  · apply (Field.div_le_iff_pos denominator).mpr
    exact (upperTravel.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct start saved.ceiling_pos.le)).trans_eq
      (by ring1)
  · apply (Field.div_le_iff_pos denominator).mpr
    exact (lowerTravel.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct finish saved.ceiling_pos.le)).trans_eq
      (by ring1)

/-- The inverse finite motions have a uniform dyadic clock modulus on the original unit fiber. -/
public theorem unmovedClock_gap (saved : inspection.CrossingAt point) {earlier later : Nat}
    (ordered : earlier ≤ later) (clock : Rational) (inUnit : 0 ≤ clock ∧ clock ≤ 1) :
    Fraction.abs (saved.unmovedClock later clock - saved.unmovedClock earlier clock) ≤
      (1 / 2 : Rational) ^ earlier / saved.rootMargin := by
  let first := saved.unmovedClock earlier clock
  let last := saved.unmovedClock later clock
  have affine := saved.affineClock_inside
  have root := saved.rootClock_inside later
  have pay := saved.rootMargin_bounds earlier
  have lastInside : 0 ≤ last ∧ last ≤ 1 :=
    inside root.1 root.2 affine.1 affine.2 inUnit.1 inUnit.2
  have lower := abs_gap_lower (x := last) (y := first) affine.1 affine.2 saved.rootMargin_pos.le pay.1 pay.2
  change Fraction.abs (last - first) * saved.rootMargin ≤
    Fraction.abs (saved.movedClock earlier last - saved.movedClock earlier first) at lower
  rw [saved.movedClock_unmovedClock earlier clock] at lower
  have close := saved.movedClock_gap ordered last lastInside
  rw [saved.movedClock_unmovedClock later clock] at close
  have same := (Bounds.Abs.abs_sub_comm_direct (saved.movedClock earlier last) clock)
  exact (Field.le_div_iff_pos saved.rootMargin_pos).mpr (lower.trans (same.trans_le close))

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt
