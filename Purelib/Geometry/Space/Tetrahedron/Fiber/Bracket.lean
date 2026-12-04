module

public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Geometry.Space.Tetrahedron.Fiber
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Finite crossing brackets on tetrahedral fibers

Restrict a level function to an original segment from one complementary
face to the other. A strict endpoint crossing gives a cache of finite
brackets. A strictly increasing restriction keeps any exact zero in
every bracket. Shared faces have the same finite brackets, including the
original endpoint observations.
-/

namespace Purelib.Geometry.Space.Tetrahedron.Fiber

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Data.Fin (Bijection)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {labels : Fin 4 → Bool}

/-- Restrict a function to the original spatial fiber and its affine clock. -/
@[expose] public def restrict (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (level : Vector3 Rational → Rational) : Rational → Rational :=
  let first := fiber.first.position vertices
  let last := fiber.last.position vertices
  fun time => level (Vector3.add (Vector3.scale (1 - time) first) (Vector3.scale time last))

/-- The restricted evaluator uses the affine combination of the two original spatial endpoints. -/
public theorem restrict_eq_affine (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (level : Vector3 Rational → Rational) (time : Rational) :
    fiber.restrict vertices level time = level (Vector3.add
      (Vector3.scale (1 - time) (fiber.first.position vertices))
      (Vector3.scale time (fiber.last.position vertices))) := (rfl)

/-- The restricted evaluation uses the original spatial image of the same tetrahedral point. -/
public theorem restrict_atTime (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (level : Vector3 Rational → Rational) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    fiber.restrict vertices level time = level ((fiber.atTime time lower upper).position vertices) :=
  congrArg level (fiber.atTime_position time lower upper vertices).symm

/-- The initial clock retains the false-face endpoint. -/
public theorem restrict_zero (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (level : Vector3 Rational → Rational) :
    fiber.restrict vertices level 0 = level (fiber.first.position vertices) := by
  apply congrArg level
  apply Vector3.ext <;> change (1 - 0) * _ + (0 : Rational) * _ = _ <;> ring1

/-- The terminal clock retains the true-face endpoint. -/
public theorem restrict_one (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (level : Vector3 Rational → Rational) :
    fiber.restrict vertices level 1 = level (fiber.last.position vertices) := by
  apply congrArg level
  apply Vector3.ext <;> change (1 - 1) * _ + (1 : Rational) * _ = _ <;> ring1

/-- The closed unit interval of the actual affine segment clock. -/
private def unit : Bounds := ⟨0, 1, by decide⟩

/-- Construct the initial bracket with the two retained physical endpoint evaluations. -/
public def bracket (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (level : Vector3 Rational → Rational)
    (negative : level (fiber.first.position vertices) < 0)
    (positive : 0 < level (fiber.last.position vertices)) :
    Bracket (fiber.restrict vertices level) 0 :=
  Bracket.ofValues unit (level (fiber.first.position vertices)) (level (fiber.last.position vertices))
    (fiber.restrict_zero vertices level).symm (fiber.restrict_one vertices level).symm
    negative.le positive.le

/-- The initial signed bracket covers exactly the original affine unit clock. -/
public theorem bracket_contains {fiber : Fiber labels} {vertices : Fin 4 → Vector3 Rational}
    {level : Vector3 Rational → Rational}
    (negative : level (fiber.first.position vertices) < 0)
    (positive : 0 < level (fiber.last.position vertices)) (time : Rational) :
    (fiber.bracket vertices level negative positive).interval.Contains time ↔ 0 ≤ time ∧ time ≤ 1 := by
  unfold bracket unit
  rfl

/-- The actual chosen half retains every zero for a strictly increasing map. -/
private theorem bisect_contains {map : Rational → Rational}
    (saved : Bracket map 0) (root : Rational) (zero : map root = 0)
    (inside : saved.interval.Contains root)
    (strict : ∀ first last, saved.interval.Contains first → saved.interval.Contains last →
      first < last → map first < map last) :
    saved.bisect.interval.Contains root := by
  have midpointInside : saved.interval.Contains (midpoint saved.interval) :=
    ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  dsimp only [Bracket.bisect]
  split
  · rename_i before
    refine ⟨?_, inside.2⟩
    by_cases after : midpoint saved.interval ≤ root
    · exact after
    · have ordered := strict root (midpoint saved.interval) inside midpointInside
        (Arithmetic.lt_of_not_ge_direct after)
      rewrite [zero] at ordered
      exact False.elim (ordered.2 before)
  · rename_i after
    refine ⟨inside.1, ?_⟩
    by_cases before : root ≤ midpoint saved.interval
    · exact before
    · have ordered := strict (midpoint saved.interval) root midpointInside inside
        (Arithmetic.lt_of_not_ge_direct before)
      rewrite [zero] at ordered
      exact False.elim (after ordered.le)

/-- Any exact rational zero of the strictly increasing restriction remains in every retained bracket.

The allowed derivative or secant proof concerns the same closed unit clock
as the original fiber. This verification also applies when one evaluation
hits exactly zero at a bisection midpoint.
-/
public theorem bracket_refine_contains (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (level : Vector3 Rational → Rational)
    (negative : level (fiber.first.position vertices) < 0)
    (positive : 0 < level (fiber.last.position vertices))
    (strict : ∀ first last : Rational, 0 ≤ first → last ≤ 1 →
      first < last → fiber.restrict vertices level first < fiber.restrict vertices level last)
    (root : Rational) (lower : 0 ≤ root) (upper : root ≤ 1)
    (zero : fiber.restrict vertices level root = 0) (depth : Nat) :
    (Bracket.latest ((fiber.bracket vertices level negative positive).refine depth)).interval.Contains root := by
  let initial := fiber.bracket vertices level negative positive
  change (Bracket.latest (initial.refine depth)).interval.Contains root
  induction depth with
  | zero =>
    rewrite [Bracket.refine_latest_zero]
    exact ⟨lower, upper⟩
  | succ depth previous =>
    rewrite [Bracket.refine_latest_succ]
    apply bisect_contains _ _ zero previous
    intro first last firstInside lastInside ordered
    have nested := initial.refine_latest_refines depth
    exact strict first last (nested.1.trans firstInside.1) (lastInside.2.trans nested.2) ordered

/-- Two ordered endpoint pairs with equal bounds are the same retained interval. -/
public theorem bounds_eq {first last : Bounds}
    (lower : first.lower = last.lower) (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

/-- Equal restrictions on the shared spatial segment choose the same retained refinement interval. -/
private theorem bisect_agrees {left right : Rational → Rational}
    (leftBracket : Bracket left 0) (rightBracket : Bracket right 0)
    (interval : leftBracket.interval = rightBracket.interval) (reading : ∀ time, left time = right time) :
    leftBracket.bisect.interval = rightBracket.bisect.interval := by
  have middle := congrArg midpoint interval
  have lower := congrArg Bounds.lower interval
  have upper := congrArg Bounds.upper interval
  have sameReading := (reading _).trans (congrArg right middle)
  dsimp only [Bracket.bisect]
  by_cases before : left (Purelib.Data.Rat.Interval.Bisection.midpoint leftBracket.interval) ≤ 0
  · have rightBefore := sameReading ▸ before
    rewrite [dite_eq_left before, dite_eq_left rightBefore]
    exact bounds_eq middle upper
  · have rightAfter := fun rightBefore => before (sameReading.symm ▸ rightBefore)
    rewrite [dite_eq_right before, dite_eq_right rightAfter]
    exact bounds_eq lower middle

/-- Two initial brackets with equal intervals and restriction values have the same latest interval at every depth. -/
public theorem refine_agrees {left right : Rational → Rational}
    (leftBracket : Bracket left 0) (rightBracket : Bracket right 0)
    (interval : leftBracket.interval = rightBracket.interval) (reading : ∀ time, left time = right time)
    (depth : Nat) :
    (Bracket.latest (leftBracket.refine depth)).interval =
      (Bracket.latest (rightBracket.refine depth)).interval := by
  induction depth with
  | zero =>
    rewrite [Bracket.refine_latest_zero, Bracket.refine_latest_zero]
    exact interval
  | succ depth previous =>
    rewrite [Bracket.refine_latest_succ, Bracket.refine_latest_succ]
    exact bisect_agrees _ _ previous reading

/-- The same two spatial endpoints give identical finite bracket data at every depth. -/
public theorem bracket_agrees {leftLabels rightLabels : Fin 4 → Bool}
    (leftFiber : Fiber leftLabels) (rightFiber : Fiber rightLabels)
    (leftVertices rightVertices : Fin 4 → Vector3 Rational) (level : Vector3 Rational → Rational)
    (firstPosition : leftFiber.first.position leftVertices = rightFiber.first.position rightVertices)
    (lastPosition : leftFiber.last.position leftVertices = rightFiber.last.position rightVertices)
    (leftNegative : level (leftFiber.first.position leftVertices) < 0)
    (leftPositive : 0 < level (leftFiber.last.position leftVertices))
    (rightNegative : level (rightFiber.first.position rightVertices) < 0)
    (rightPositive : 0 < level (rightFiber.last.position rightVertices))
    (depth : Nat) :
    let leftSaved := Bracket.latest ((leftFiber.bracket leftVertices level leftNegative leftPositive).refine depth)
    let rightSaved := Bracket.latest ((rightFiber.bracket rightVertices level rightNegative rightPositive).refine depth)
    leftSaved.interval = rightSaved.interval ∧
      leftSaved.lowerValue = rightSaved.lowerValue ∧ leftSaved.upperValue = rightSaved.upperValue := by
  let leftStart := leftFiber.bracket leftVertices level leftNegative leftPositive
  let rightStart := rightFiber.bracket rightVertices level rightNegative rightPositive
  let leftSaved := Bracket.latest (leftStart.refine depth)
  let rightSaved := Bracket.latest (rightStart.refine depth)
  change leftSaved.interval = rightSaved.interval ∧
    leftSaved.lowerValue = rightSaved.lowerValue ∧ leftSaved.upperValue = rightSaved.upperValue
  have readings (time : Rational) :
      leftFiber.restrict leftVertices level time = rightFiber.restrict rightVertices level time := by
    change level (Vector3.add (Vector3.scale (1 - time) (leftFiber.first.position leftVertices))
      (Vector3.scale time (leftFiber.last.position leftVertices))) =
        level (Vector3.add (Vector3.scale (1 - time) (rightFiber.first.position rightVertices))
          (Vector3.scale time (rightFiber.last.position rightVertices)))
    rewrite [firstPosition, lastPosition]
    rfl
  have sameInterval := refine_agrees leftStart rightStart
    (rfl : leftStart.interval = rightStart.interval) readings depth
  refine ⟨sameInterval, ?_, ?_⟩
  · exact leftSaved.lower_eq.trans ((readings _).trans
      ((congrArg (rightFiber.restrict rightVertices level) (congrArg Bounds.lower sameInterval)).trans
        rightSaved.lower_eq.symm))
  · exact leftSaved.upper_eq.trans ((readings _).trans
      ((congrArg (rightFiber.restrict rightVertices level) (congrArg Bounds.upper sameInterval)).trans
        rightSaved.upper_eq.symm))

/-- Refining either occurrence of a shared face yields the same clock bracket and evaluated endpoints.

The original supported weights, vertex positions and labels identify the
same oriented fiber on both incident tetrahedra. The two refinements keep
their own original bracket owners.
-/
public theorem sharedBracket_agrees {left right : Barycentric}
    {leftLabels rightLabels : Fin 4 → Bool}
    (order : Bijection 4 4) (weights : ∀ index, left.weight index = right.weight (order.forward index))
    (labelsAgree : ∀ index, left.weight index ≠ 0 → leftLabels index = rightLabels (order.forward index))
    (leftMixed : left.Mixed leftLabels) (rightMixed : right.Mixed rightLabels)
    (leftVertices rightVertices : Fin 4 → Vector3 Rational)
    (vertices : ∀ index, left.weight index ≠ 0 → leftVertices index = rightVertices (order.forward index))
    (level : Vector3 Rational → Rational)
    (leftNegative : level ((left.fiber leftLabels leftMixed).first.position leftVertices) < 0)
    (leftPositive : 0 < level ((left.fiber leftLabels leftMixed).last.position leftVertices))
    (rightNegative : level ((right.fiber rightLabels rightMixed).first.position rightVertices) < 0)
    (rightPositive : 0 < level ((right.fiber rightLabels rightMixed).last.position rightVertices))
    (depth : Nat) :
    let leftSaved := Bracket.latest
      (((left.fiber leftLabels leftMixed).bracket leftVertices level leftNegative leftPositive).refine depth)
    let rightSaved := Bracket.latest
      (((right.fiber rightLabels rightMixed).bracket rightVertices level rightNegative rightPositive).refine depth)
    leftSaved.interval = rightSaved.interval ∧
      leftSaved.lowerValue = rightSaved.lowerValue ∧ leftSaved.upperValue = rightSaved.upperValue := by
  let leftFiber := left.fiber leftLabels leftMixed
  let rightFiber := right.fiber rightLabels rightMixed
  have endpoints := Barycentric.fiber_position_agrees order weights labelsAgree leftMixed rightMixed
    leftVertices rightVertices vertices
  exact leftFiber.bracket_agrees rightFiber leftVertices rightVertices level endpoints.1 endpoints.2
    leftNegative leftPositive rightNegative rightPositive depth

end Purelib.Geometry.Space.Tetrahedron.Fiber
