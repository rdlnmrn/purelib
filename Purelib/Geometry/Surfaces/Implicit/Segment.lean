module

public import Purelib.Geometry.Surfaces.Implicit.Crossing
public import Purelib.Data.Rat.Interval.Arithmetic.Width
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Directional secants of an implicit equation in a box

Between two original points of the box, change one coordinate at a time.
Each exact change uses the original polynomial's secant bounds in that
coordinate. The sum encloses the directional secant on an affine segment
whose displacement vector is in the supplied ranges.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
  (abs_nonneg_direct add_le_add_direct lt_of_sub_pos_direct mul_le_mul_direct
    mul_le_mul_of_nonneg_left_direct mul_pos_direct neg_le_neg_direct sub_pos_direct)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct)
open Interval (Bounds)
open Interval.Arithmetic (add add_contains mul mul_contains)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Retain the independently computed secant range of every original coordinate. -/
public abbrev SecantRanges (equation : Sparse Rational 3) (box : Box) :=
  (axis : Fin 3) → AxisSecants equation box axis

namespace SecantRanges

/-- The three coordinate secants of the original equation on the same box. -/
public def ofEquation (equation : Sparse Rational 3) (box : Box) : SecantRanges equation box :=
  let first := AxisSecants.ofEquation equation box 0
  let second := AxisSecants.ofEquation equation box 1
  let third := AxisSecants.ofEquation equation box 2
  Fin.cases first (fun tail => Fin.cases second (fun rest => Fin.cases third (fun empty => Fin.elim0 empty) rest) tail)

/-- An intermediate point after replacing an initial segment of the coordinate bank. -/
private def stepped (first last : Fin 3 → Rational) (count : Nat) (coordinate : Fin 3) : Rational :=
  if coordinate.val < count then last coordinate else first coordinate

/-- The intermediate point keeps each of its coordinates inside the same original box. -/
private theorem stepped_inside {box : Box} {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last) (count : Nat) :
    box.Contains (stepped first last count) := by
  intro coordinate
  unfold stepped
  split
  · exact lastInside coordinate
  · exact firstInside coordinate

/-- A step changes only its original coordinate. -/
private theorem stepped_agree (first last : Fin 3 → Rational) (axis coordinate : Fin 3)
    (different : coordinate ≠ axis) :
    stepped first last axis.val coordinate = stepped first last (axis.val + 1) coordinate := by
  have valuesDifferent : coordinate.val ≠ axis.val := fun equal => different (Fin.ext equal)
  unfold stepped
  by_cases before : coordinate.val < axis.val
  · rw [ite_eq_left before, ite_eq_left (Nat.lt_trans before (Nat.lt_succ_self _))]
  · have alsoNotBefore : ¬ coordinate.val < axis.val + 1 := by omega0
    rw [ite_eq_right before, ite_eq_right alsoNotBefore]

/-- Each step has an exact factor enclosed by its retained original coordinate range. -/
private theorem step_factor {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last) (axis : Fin 3) :
    ∃ factor, (saved axis).range.Contains factor ∧
      equation.eval (stepped first last (axis.val + 1)) - equation.eval (stepped first last axis.val) =
        (last axis - first axis) * factor := by
  have factor := equation.eval_sub_eq_mul_secant box.axis axis
    (stepped first last axis.val) (stepped first last (axis.val + 1))
    (stepped_inside firstInside lastInside _) (stepped_inside firstInside lastInside _)
    (fun coordinate => stepped_agree first last axis coordinate)
  have firstRead : stepped first last axis.val axis = first axis := ite_eq_right (Nat.lt_irrefl _)
  have lastRead : stepped first last (axis.val + 1) axis = last axis := ite_eq_left (Nat.lt_succ_self _)
  rw [firstRead, lastRead] at factor
  rw [(saved axis).range_eq]
  exact factor

/-- The interval for the directional slope when the segment displacement lies in these ranges. -/
public def directional {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) (displacement : Fin 3 → Bounds) : Bounds :=
  add (add (mul (displacement 0) (saved 0).range) (mul (displacement 1) (saved 1).range))
    (mul (displacement 2) (saved 2).range)

/-- The usual coordinate pairing in the retained ambient order. -/
@[expose] public def coordinatePairing (first last : Fin 3 → Rational) : Rational :=
  first 0 * last 0 + first 1 * last 1 + first 2 * last 2

/-- The directional interval encloses the pairing of any original enclosed displacement and factors. -/
public theorem directional_contains {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) {displacement : Fin 3 → Bounds} {vector factors : Fin 3 → Rational}
    (vectorInside : ∀ axis, (displacement axis).Contains (vector axis))
    (factorsInside : ∀ axis, (saved axis).range.Contains (factors axis)) :
    (saved.directional displacement).Contains (coordinatePairing vector factors) :=
  add_contains _ _ (add_contains _ _
    (mul_contains _ _ (vectorInside 0) (factorsInside 0))
    (mul_contains _ _ (vectorInside 1) (factorsInside 1)))
    (mul_contains _ _ (vectorInside 2) (factorsInside 2))

/-- Three factors in the retained coordinate intervals give the exact equation increment. -/
public theorem coordinateFactors {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last) :
    ∃ factors : Fin 3 → Rational, (∀ coordinate, (saved coordinate).range.Contains (factors coordinate)) ∧
      equation.eval last - equation.eval first =
        coordinatePairing (fun coordinate => last coordinate - first coordinate) factors := by
  rcases saved.step_factor firstInside lastInside 0 with ⟨x, xInside, xFactor⟩
  rcases saved.step_factor firstInside lastInside 1 with ⟨y, yInside, yFactor⟩
  rcases saved.step_factor firstInside lastInside 2 with ⟨z, zInside, zFactor⟩
  change equation.eval (stepped first last 1) - equation.eval (stepped first last 0) =
    (last 0 - first 0) * x at xFactor
  change equation.eval (stepped first last 2) - equation.eval (stepped first last 1) =
    (last 1 - first 1) * y at yFactor
  change equation.eval (stepped first last 3) - equation.eval (stepped first last 2) =
    (last 2 - first 2) * z at zFactor
  have initial : equation.eval (stepped first last 0) = equation.eval first :=
    equation.eval_congr _ _ (fun axis => ite_eq_right (Nat.not_lt_zero axis.val))
  have finish : equation.eval (stepped first last 3) = equation.eval last :=
    equation.eval_congr _ _ (fun axis => ite_eq_left axis.isLt)
  rw [initial] at xFactor
  rw [finish] at zFactor
  let factors : Fin 3 → Rational :=
    Fin.cases x (fun tail => Fin.cases y (fun rest => Fin.cases z Fin.elim0 rest) tail)
  refine ⟨factors, ?_, ?_⟩
  · exact Fin.cases xInside (fun tail =>
      Fin.cases yInside (fun rest => Fin.cases zInside (fun impossible => Fin.elim0 impossible) rest) tail)
  · calc
      _ = (equation.eval (stepped first last 1) - equation.eval first) +
          (equation.eval (stepped first last 2) - equation.eval (stepped first last 1)) +
          (equation.eval last - equation.eval (stepped first last 2)) := by ring1
      _ = _ := by
        rw [xFactor, yFactor, zFactor]
        rfl

/-- Along an original coordinate line, the exact equation increment uses that coordinate's retained secant. -/
public theorem axisFactor {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) (axis : Fin 3) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (same : ∀ other, other ≠ axis → first other = last other) :
    ∃ factor, (saved axis).range.Contains factor ∧
      equation.eval last - equation.eval first = (last axis - first axis) * factor := by
  obtain ⟨factors, inside, exactGap⟩ := saved.coordinateFactors firstInside lastInside
  refine ⟨factors axis, inside axis, exactGap.trans ?_⟩
  have otherGap (other : Fin 3) (different : other ≠ axis) : last other - first other = 0 := by
    rw [same other different, sub_self]
  have all : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases all axis with sameAxis | sameAxis | sameAxis <;> subst axis
  · rw [coordinatePairing, otherGap 1 (by decide +kernel), otherGap 2 (by decide +kernel), zero_mul, zero_mul,
      add_zero, add_zero]
  · rw [coordinatePairing, otherGap 0 (by decide +kernel), otherGap 2 (by decide +kernel), zero_mul, zero_mul,
      zero_add, add_zero]
  · rw [coordinatePairing, otherGap 0 (by decide +kernel), otherGap 1 (by decide +kernel), zero_mul, zero_mul,
      zero_add, zero_add]

/-- An affine displacement has an exact slope in the original directional interval.

The same signed clock difference multiplies every coordinate displacement.
The bound allows either sign of that clock difference and also admits zero.
-/
public theorem factor {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) (displacement : Fin 3 → Bounds)
    {first last vector : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (vectorInside : ∀ axis, (displacement axis).Contains (vector axis))
    (clockGap : Rational) (changes : ∀ axis, last axis - first axis = clockGap * vector axis) :
    ∃ slope, (saved.directional displacement).Contains slope ∧
      equation.eval last - equation.eval first = clockGap * slope := by
  rcases saved.coordinateFactors firstInside lastInside with ⟨factors, factorsInside, exactFactors⟩
  refine ⟨coordinatePairing vector factors, saved.directional_contains vectorInside factorsInside, ?_⟩
  rw [exactFactors, coordinatePairing, coordinatePairing, changes 0, changes 1, changes 2]
  ring1

/-- The retained coordinate magnitudes pay the absolute change in the original equation. -/
public theorem abs_eval_sub_le {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last) :
    Fraction.abs (equation.eval last - equation.eval first) ≤
      coordinatePairing (fun coordinate => Fraction.abs (last coordinate - first coordinate))
        (fun coordinate => (saved coordinate).range.magnitude) := by
  rcases saved.coordinateFactors firstInside lastInside with ⟨factors, inside, read⟩
  let gap := fun coordinate => last coordinate - first coordinate
  let product := fun coordinate => gap coordinate * factors coordinate
  have pay (coordinate : Fin 3) :
      Fraction.abs (product coordinate) ≤ Fraction.abs (gap coordinate) *
        (saved coordinate).range.magnitude := by
    have magnitude := (saved coordinate).range.abs_le_magnitude (inside coordinate)
    change Fraction.abs (gap coordinate * factors coordinate) ≤ _
    rw [abs_mul_direct]
    exact mul_le_mul_of_nonneg_left_direct magnitude (abs_nonneg_direct _)
  rw [read]
  change Fraction.abs (product 0 + product 1 + product 2) ≤ _
  exact (abs_add_le_direct _ _).trans
    (add_le_add_direct ((abs_add_le_direct _ _).trans (add_le_add_direct (pay 0) (pay 1))) (pay 2))

/-- The error after subtracting the exact original polynomial linearization at the first point. -/
@[expose] public def affineError (equation : Sparse Rational 3) (first last : Fin 3 → Rational) : Rational :=
  equation.eval last - equation.eval first -
    coordinatePairing (fun coordinate => last coordinate - first coordinate)
      (fun coordinate => (equation.coordinateDerivative coordinate).eval first)

/-- The original axial secant widths pay the polynomial's affine error.

Every coordinate change contributes at most its absolute displacement
times its retained secant width. The first point's exact derivative lies in
the same interval as the secant of that coordinate step.
-/
public theorem abs_affineError_le {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last) :
    Fraction.abs (affineError equation first last) ≤
      coordinatePairing (fun coordinate => Fraction.abs (last coordinate - first coordinate))
        (fun coordinate => (saved coordinate).range.width) := by
  rcases saved.coordinateFactors firstInside lastInside with ⟨factors, factorsInside, exactFactors⟩
  let gap := fun coordinate => last coordinate - first coordinate
  let derivative := fun coordinate => (equation.coordinateDerivative coordinate).eval first
  let error := fun coordinate => gap coordinate * (factors coordinate - derivative coordinate)
  have exactError : affineError equation first last = error 0 + error 1 + error 2 := by
    rw [affineError, exactFactors]
    dsimp only [coordinatePairing, error, gap, derivative]
    ring1
  have pay (coordinate : Fin 3) :
      Fraction.abs (error coordinate) ≤ Fraction.abs (gap coordinate) * (saved coordinate).range.width := by
    have partialInside : (saved coordinate).range.Contains (derivative coordinate) :=
      (saved coordinate).derivative_contains firstInside
    have absolute := (saved coordinate).range.abs_sub_le_width (factorsInside coordinate) partialInside
    rw [show error coordinate = gap coordinate * (factors coordinate - derivative coordinate) from rfl,
      abs_mul_direct]
    exact mul_le_mul_of_nonneg_left_direct absolute
      (abs_nonneg_direct _)
  rw [exactError]
  exact (abs_add_le_direct _ _).trans
    (add_le_add_direct
      ((abs_add_le_direct _ _).trans
        (add_le_add_direct (pay 0) (pay 1)))
      (pay 2))

/-- Coefficient-computed secant widths give a quadratic affine remainder over the original box.

The radius bounds the magnitude of every coordinate interval. The
diameter bounds every retained width. The sum of the three original
secant width coefficients multiplies the square of that diameter.
-/
public theorem abs_affineError_le_quadratic {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    {radius diameter : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (widths : ∀ axis, (box.axis axis).width ≤ diameter) :
    let coefficient := equation.secantWidthCoefficient radius
    Fraction.abs (affineError equation first last) ≤
      (coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2 := by
  dsimp only
  have nonnegative := (box.axis 0).width_nonneg.trans (widths 0)
  have pay (axis : Fin 3) : Fraction.abs (last axis - first axis) * (saved axis).range.width ≤
      diameter * (equation.secantWidthCoefficient radius axis * diameter) := by
    have small := ((box.axis axis).abs_sub_le_width (lastInside axis) (firstInside axis)).trans (widths axis)
    have width : (saved axis).range.width ≤ equation.secantWidthCoefficient radius axis * diameter := by
      rw [(saved axis).range_eq]
      exact equation.encloseSecant_width_le box.axis axis magnitudes widths
    exact mul_le_mul_direct small width (saved axis).range.width_nonneg nonnegative
  exact (saved.abs_affineError_le firstInside lastInside).trans
    ((add_le_add_direct (add_le_add_direct (pay 0) (pay 1)) (pay 2)).trans_eq (by ring1))

/-- The ambient polynomial's quadratic remainder on the two original points' coordinate hull. -/
public theorem abs_affineError_le_of_gaps (equation : Sparse Rational 3) {box : Box}
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    {radius diameter : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (last axis - first axis) ≤ diameter) :
    let coefficient := equation.secantWidthCoefficient radius
    Fraction.abs (affineError equation first last) ≤
      (coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2 := by
  let hull := Box.between first last
  have inside := Box.between_refines firstInside lastInside
  have hullMagnitudes (axis : Fin 3) : (hull.axis axis).magnitude ≤ radius := by
    have lower := (inside axis).1
    have upper := (inside axis).2
    apply (Fraction.Order.Basic.max_le ?_ ?_).trans (magnitudes axis)
    · exact (neg_le_neg_direct lower).trans (Fraction.Order.Basic.le_max_left _ _)
    · exact upper.trans (Fraction.Order.Basic.le_max_right _ _)
  have hullWidths (axis : Fin 3) : (hull.axis axis).width ≤ diameter := by
    change ((Box.between first last).axis axis).width ≤ diameter
    rw [Box.between_width]
    exact gaps axis
  exact (ofEquation equation hull).abs_affineError_le_quadratic
    (Box.between_contains_first first last) (Box.between_contains_last first last) hullMagnitudes hullWidths

/-- A strictly positive directional interval proves increase between two points of the original segment. -/
public theorem eval_lt {equation : Sparse Rational 3} {box : Box}
    (saved : SecantRanges equation box) (displacement : Fin 3 → Bounds)
    (strict : 0 < (saved.directional displacement).lower)
    {first last vector : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (vectorInside : ∀ axis, (displacement axis).Contains (vector axis))
    {clockGap : Rational} (clockPositive : 0 < clockGap)
    (changes : ∀ axis, last axis - first axis = clockGap * vector axis) :
    equation.eval first < equation.eval last := by
  rcases saved.factor displacement firstInside lastInside vectorInside clockGap changes with
    ⟨slope, slopeInside, exactFactor⟩
  apply lt_of_sub_pos_direct
  rw [exactFactor]
  exact mul_pos_direct clockPositive (strict.trans_le slopeInside.1)

end SecantRanges

end Purelib.Geometry.Surfaces.Implicit
