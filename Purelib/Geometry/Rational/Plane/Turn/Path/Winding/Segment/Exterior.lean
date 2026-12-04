module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Signed affine exterior turns at original sector openings -/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

variable {parameter : Rational}

/-- Rotate the relative opening with the outgoing endpoint to recover the original incoming backward ray. -/
private theorem cross_opening (positive : 0 < parameter) (incoming outgoing opening : Direction parameter)
    (original : Direction.multiply positive outgoing opening = incoming.opposite) :
    Direction.rotationScale outgoing Direction.one opening * Direction.cross Direction.one opening =
      Direction.cross incoming outgoing := by
  have rotated := Direction.cross_multiply_left positive outgoing Direction.one opening
  rw [Direction.multiply_one, original, Direction.cross_opposite_right, Direction.cross_reverse, neg_neg] at rotated
  exact rotated.symm

/-- One positive opening before the half-turn cut has its original positive exterior complement. -/
private theorem exterior_positive (positive : 0 < parameter) (incoming outgoing opening : Direction parameter)
    (original : Direction.multiply positive outgoing opening = incoming.opposite)
    (upper : 0 < opening.value.im) :
    Lifted.positiveTurn positive (Direction.multiply positive incoming.conjugate outgoing) =
      Lifted.compose (Lifted.halfTurn positive) (Lifted.positiveTurn positive opening).inverse := by
  let corner := Direction.multiply positive incoming.conjugate outgoing
  have product : Direction.multiply positive opening corner = Direction.one.opposite := by
    dsimp only [corner]
    rw [Direction.multiply_comm positive opening, Direction.multiply_assoc, original,
      Direction.multiply_comm positive incoming.conjugate, Direction.multiply_opposite_left,
      Direction.multiply_conjugate]
  have ordered : Direction.Before opening Direction.one.opposite :=
    .inl ⟨.inl upper, Direction.not_upper_opposite_one⟩
  have carry : Direction.carry positive opening corner = 0 := by
    unfold Direction.carry
    rw [product]
    exact Direction.branchCarry_of_not_before opening Direction.one.opposite
      (Direction.before_asymm _ _ ordered)
  have half : Lifted.compose (Lifted.positiveTurn positive opening) (Lifted.positiveTurn positive corner) =
      Lifted.halfTurn positive := Lifted.ext product (by
        rw [Lifted.compose_winding]
        change 0 + 0 + Direction.carry positive opening corner = 0
        rw [carry]
        rfl)
  apply Lifted.compose_left_cancel (Lifted.positiveTurn positive opening)
  rw [half, ← Lifted.compose_assoc, Lifted.compose_comm (Lifted.positiveTurn positive opening),
    Lifted.compose_assoc, Lifted.compose_inverse, Lifted.compose_zero]

/-- One proper reflex opening has an exterior complement which reverses the actual reverse half-plane turn. -/
private theorem exterior_negative (positive : 0 < parameter) (incoming outgoing opening : Direction parameter)
    (original : Direction.multiply positive outgoing opening = incoming.opposite)
    (lower : opening.value.im < 0) :
    (Lifted.positiveTurn positive (Direction.multiply positive outgoing.conjugate incoming)).inverse =
      Lifted.compose (Lifted.halfTurn positive) (Lifted.positiveTurn positive opening).inverse := by
  have reverse : Direction.multiply positive outgoing.conjugate incoming = opening.opposite := by
    apply Direction.multiply_left_cancel positive outgoing
    rw [← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply,
      Direction.multiply_comm positive outgoing opening.opposite, Direction.multiply_opposite_left,
      Direction.multiply_comm positive opening outgoing, original, Direction.opposite_opposite]
  have product : Direction.multiply positive Direction.one.opposite opening.opposite = opening := by
    rw [Direction.multiply_opposite_left, Direction.one_multiply, Direction.opposite_opposite]
  have ordered : Direction.Before Direction.one.opposite opening := .inr
    ⟨⟨fun impossible => False.elim (Direction.not_upper_opposite_one impossible),
      fun impossible => False.elim (lower.not_ge (Direction.im_nonneg_of_upper opening impossible))⟩, by
      change (0 : Rational) < -1 * opening.value.im - 0 * opening.value.re
      rw [show -1 * opening.value.im - 0 * opening.value.re = -opening.value.im by ring1]
      have reversed := Arithmetic.neg_lt_neg_direct lower
      rwa [neg_zero] at reversed⟩
  have carry : Direction.carry positive Direction.one.opposite opening.opposite = 0 := by
    unfold Direction.carry
    rw [product]
    exact Direction.branchCarry_of_not_before Direction.one.opposite opening
      (Direction.before_asymm _ _ ordered)
  have opened : Lifted.compose (Lifted.halfTurn positive) (Lifted.positiveTurn positive opening.opposite) =
      Lifted.positiveTurn positive opening := Lifted.ext product (by
        rw [Lifted.compose_winding]
        change 0 + 0 + Direction.carry positive Direction.one.opposite opening.opposite = 0
        rw [carry]
        rfl)
  rw [reverse, ← opened, Lifted.inverse_compose_eq, ← Lifted.compose_assoc, Lifted.compose_inverse,
    Lifted.zero_compose]


/-- A genuine affine scan turns by the signed complement of its actual sector opening.

The opening starts on the outgoing ray and ends on the backwards
incoming ray. Its distinct endpoints exclude a reversal cusp. Both
strict sign cases follow the independent affine traversal, and the
collinear case derives its whole-coordinate sign from the same original
endpoint normalizations.
-/
public theorem turn_of_affine_opening {edge : PolynomialEdge} (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (startTime : edge.start = 0) (stopTime : edge.stop = 1) (comparison : Comparison edge parameter)
    (opening : Direction parameter)
    (original : Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction opening =
      comparison.traversal.initial.direction.opposite)
    (distinct : opening ≠ Direction.one) :
    comparison.traversal.turn = Lifted.compose (Lifted.halfTurn comparison.traversal.positive)
      (Lifted.positiveTurn comparison.traversal.positive opening).inverse := by
  let positive := comparison.traversal.positive
  let initial := comparison.traversal.initial
  let terminal := comparison.traversal.terminal
  have lower := comparison.start_eq.trans startTime
  have upper := comparison.stop_eq.trans stopTime
  have initialReal : start.re = initial.length * initial.direction.value.re := by
    have coordinate := congrArg (fun value : Pair Rational parameter => value.re) initial.source_eq
    change edge.realPart.eval comparison.interval.lower = _ at coordinate
    conv at coordinate => lhs; rw [lower, real 0, zero_mul, add_zero]
    exact coordinate
  have initialImaginary : start.im = initial.length * initial.direction.value.im := by
    have coordinate := congrArg (fun value : Pair Rational parameter => value.im) initial.source_eq
    change edge.imagPart.eval comparison.interval.lower = _ at coordinate
    conv at coordinate => lhs; rw [lower, imaginary 0, zero_mul, add_zero]
    exact coordinate
  have terminalReal : finish.re = terminal.length * terminal.direction.value.re := by
    have coordinate := congrArg (fun value : Pair Rational parameter => value.re) terminal.source_eq
    change edge.realPart.eval comparison.interval.upper = _ at coordinate
    conv at coordinate => lhs; rw [upper, real 1, one_mul]
    exact (show finish.re = start.re + (finish.re - start.re) by ring1).trans coordinate
  have terminalImaginary : finish.im = terminal.length * terminal.direction.value.im := by
    have coordinate := congrArg (fun value : Pair Rational parameter => value.im) terminal.source_eq
    change edge.imagPart.eval comparison.interval.upper = _ at coordinate
    conv at coordinate => lhs; rw [upper, imaginary 1, one_mul]
    exact (show finish.im = start.im + (finish.im - start.im) by ring1).trans coordinate
  have cross := cross_opening positive initial.direction terminal.direction opening original
  have openingCross : Direction.cross Direction.one opening = opening.value.im := by
    change 1 * opening.value.im - 0 * opening.value.re = opening.value.im
    ring1
  have actualDeterminant :
      (initial.length * terminal.length * Direction.rotationScale terminal.direction Direction.one opening) *
        opening.value.im = start.re * finish.im - start.im * finish.re := by
    rw [← openingCross, mul_assoc, cross, initialReal, initialImaginary, terminalReal, terminalImaginary]
    unfold Direction.cross
    ring1
  have scalePositive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct initial.positive terminal.positive)
    (Direction.rotationScale_pos positive terminal.direction Direction.one opening)
  rcases lt_trichotomy opening.value.im 0 with backward | flat | forward
  · have orientation : start.re * finish.im - start.im * finish.re < 0 := by
      rw [← actualDeterminant]
      exact Arithmetic.mul_neg_of_pos_of_neg_direct scalePositive backward
    exact (turn_of_affine_negative edge start finish real imaginary startTime stopTime comparison orientation).trans
      (exterior_negative positive initial.direction terminal.direction opening original backward)
  · have openingFlat : Direction.cross Direction.one opening = 0 := openingCross.trans flat
    have opposite : opening = Direction.one.opposite := by
      have same := ((Direction.cross_zero_iff Direction.one opening).mp openingFlat).resolve_left
        (fun same => distinct same.symm)
      exact (Direction.opposite_opposite opening).symm.trans (congrArg Direction.opposite same.symm)
    have coincident : terminal.direction = initial.direction := by
      have same := original
      rw [opposite, Direction.multiply_comm positive terminal.direction, Direction.multiply_opposite_left,
        Direction.one_multiply] at same
      have reduced := congrArg Direction.opposite same
      rw [Direction.opposite_opposite, Direction.opposite_opposite] at reduced
      exact reduced
    have selected : ∃ axis : Bool, 0 < (if axis then start.im else start.re) *
        (if axis then finish.im else finish.re) := by
      by_cases nonzero : initial.direction.value.re = 0
      · have imagNonzero : initial.direction.value.im ≠ 0 := by
          intro zero
          exact initial.direction.nonzero (Pair.ext nonzero zero)
        refine ⟨true, ?_⟩
        change 0 < start.im * finish.im
        rw [initialImaginary, terminalImaginary, coincident,
          show (initial.length * initial.direction.value.im) * (terminal.length * initial.direction.value.im) =
            (initial.length * terminal.length) * initial.direction.value.im ^ 2 by ring1]
        exact Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct initial.positive terminal.positive)
          (Arithmetic.exact_rational_sq_pos imagNonzero)
      · refine ⟨false, ?_⟩
        change 0 < start.re * finish.re
        rw [initialReal, terminalReal, coincident,
          show (initial.length * initial.direction.value.re) * (terminal.length * initial.direction.value.re) =
            (initial.length * terminal.length) * initial.direction.value.re ^ 2 by ring1]
        exact Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct initial.positive terminal.positive)
          (Arithmetic.exact_rational_sq_pos nonzero)
    obtain ⟨axis, sameSign⟩ := selected
    have products : CoordinateProducts comparison axis := by
      intro time inside
      have normalized : (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time := by
        change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at inside
        rw [lower, upper] at inside
        exact inside
      have retained := Segment.coordinate_product_pos start finish axis sameSign time normalized
      cases axis with
      | false =>
        change 0 < edge.realPart.eval comparison.interval.lower * edge.realPart.eval time
        rw [lower, real 0, real time, zero_mul, add_zero]
        change 0 < start.re * (Segment.segment coordinatePolynomial start finish).realPart.eval time at retained
        rwa [Segment.coordinate_real] at retained
      | true =>
        change 0 < edge.imagPart.eval comparison.interval.lower * edge.imagPart.eval time
        rw [lower, imaginary 0, imaginary time, zero_mul, add_zero]
        change 0 < start.im * (Segment.segment coordinatePolynomial start finish).imagPart.eval time at retained
        rwa [Segment.coordinate_imaginary] at retained
    rw [opposite]
    exact (turn_eq_zero_of_coordinate_products comparison axis products coincident).trans
      (Lifted.compose_inverse (Lifted.halfTurn positive)).symm
  · have orientation := (Arithmetic.mul_pos_direct scalePositive forward).trans_eq actualDeterminant
    exact (turn_of_affine edge start finish real imaginary startTime stopTime comparison orientation).trans
      (exterior_positive positive initial.direction terminal.direction opening original forward)

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
