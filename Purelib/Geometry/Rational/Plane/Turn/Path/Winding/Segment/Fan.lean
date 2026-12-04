module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Exterior
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Data.List.OfFn.Basic

/-! # Affine exterior turns of ordered open fans -/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

variable {parameter : Rational}

/-- The retained affine corner scan is the half-turn complement of the complete original open fan.

The actual ordered positive sectors start on the outgoing boundary ray,
placed at the included cut, and end on the backwards incoming ray.
Uniqueness of that half-open cut excludes an additional full turn.
The lift retains reflex turns and the zero turn at a straight subdivision.
-/
public theorem turn_of_affine_fan {edge : PolynomialEdge} (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (startTime : edge.start = 0) (stopTime : edge.stop = 1) (comparison : Comparison edge parameter)
    {Item : Type*} {count : Nat} (directions initial terminal : Item → Direction parameter)
    (items : Fin (count + 1) → Item)
    (joined : ∀ index : Fin count, initial (items index.succ) = terminal (items index.castSucc))
    (products : ∀ index, Direction.multiply comparison.traversal.positive
      (initial (items index)) (directions (items index)) = terminal (items index))
    (proper : ∀ index, 0 < Direction.cross (initial (items index)) (terminal (items index)))
    (startRay : initial (items 0) = Direction.one) (distinct : (List.ofFn items).Nodup)
    (endRay : Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction
      (terminal (items (Fin.last count))) = comparison.traversal.initial.direction.opposite)
    (endDistinct : terminal (items (Fin.last count)) ≠ Direction.one)
    (unique : ∀ item ∈ List.ofFn items, 0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item) → item = items 0) :
    comparison.traversal.turn = Lifted.compose (Lifted.halfTurn comparison.traversal.positive)
      (Lifted.sum comparison.traversal.positive
        (fun item => Lifted.positiveTurn comparison.traversal.positive (directions item))
        (List.ofFn items)).inverse := by
  have member : items 0 ∈ List.ofFn items := OfFn.Basic.mem_ofFn.mpr ⟨0, rfl⟩
  have first := proper 0
  rewrite [startRay] at first
  have inside : 0 ≤ Direction.cross (initial (items 0)) Direction.one ∧
      0 < Direction.cross Direction.one (terminal (items 0)) :=
    ⟨by rewrite [startRay, Direction.cross_self]; exact le_rfl, first⟩
  have opening := Lifted.sum_positive_turns_open_of_unique_cut comparison.traversal.positive
    directions initial terminal items joined products proper startRay distinct (items 0) member inside unique
  have before := (Direction.one_before_iff _).mpr endDistinct
  rewrite [ite_eq_left before] at opening
  change _ = Lifted.compose _ (Lifted.zero comparison.traversal.positive) at opening
  rewrite [Lifted.compose_zero] at opening
  rw [opening]
  exact turn_of_affine_opening start finish real imaginary startTime stopTime comparison
    (terminal (items (Fin.last count))) endRay endDistinct

/-- A straight affine corner has zero lift when its actual endpoint tangent directions agree. -/
public theorem turn_of_affine_straight {edge : PolynomialEdge} (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (startTime : edge.start = 0) (stopTime : edge.stop = 1) (comparison : Comparison edge parameter)
    (straight : comparison.traversal.terminal.direction = comparison.traversal.initial.direction) :
    comparison.traversal.turn = Lifted.zero comparison.traversal.positive := by
  let positive := comparison.traversal.positive
  have original : Direction.multiply positive comparison.traversal.terminal.direction Direction.one.opposite =
      comparison.traversal.initial.direction.opposite := by
    rewrite [straight, Direction.multiply_comm positive, Direction.multiply_opposite_left, Direction.one_multiply]
    rfl
  have distinct : (Direction.one : Direction parameter).opposite ≠ Direction.one := by
    exact fun same => Direction.not_upper_opposite_one (same.symm ▸ Direction.upper_one)
  have exterior := turn_of_affine_opening start finish real imaginary startTime stopTime comparison
    Direction.one.opposite original distinct
  change _ = Lifted.compose (Lifted.halfTurn positive) (Lifted.halfTurn positive).inverse at exterior
  exact exterior.trans (Lifted.compose_inverse _)

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
