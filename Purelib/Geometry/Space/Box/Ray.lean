module

public import Purelib.Geometry.Space.Box.Basic
import Purelib.Data.Fin.Check
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact forward ray exits of a rational spatial box -/

namespace Purelib.Geometry.Space.Box

open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- The forward boundary intersection of a ray from the interior of the original box.

The first exit retains its positive clock and an actual limiting original
face. Every nonnegative clock is inside the original box exactly when it
is no larger than the retained exit clock. This includes ties at edges
and corners.
-/
public structure RayExit (box : Box) (origin direction : Fin 3 → Rational) where
  /-- The positive first exit clock. -/
  clock : Rational
  /-- The exit is strictly forward of the original origin. -/
  positive : 0 < clock
  /-- The original limiting face coordinate. -/
  axis : Fin 3
  /-- The original limiting face side. -/
  upper : Bool
  /-- The same original ray at the exit clock reads that limiting face coordinate. -/
  face_eq : origin axis + clock * direction axis = box.endpoint axis upper
  /-- The entire forward in-box clock interval ends at this exact exit. -/
  contains_iff : ∀ time, 0 ≤ time →
    (box.Contains (fun axis => origin axis + time * direction axis) ↔ time ≤ clock)

namespace RayExit

variable {box : Box} {origin direction : Fin 3 → Rational}

/-- Read the original spatial coordinates of the first forward exit. -/
@[expose] public def point (saved : RayExit box origin direction) (axis : Fin 3) : Rational :=
  origin axis + saved.clock * direction axis

/-- The exit point is in the original box. -/
public theorem inside (saved : RayExit box origin direction) : box.Contains saved.point :=
  (saved.contains_iff saved.clock saved.positive.le).mpr (Basic.le_refl _)

/-- The exit point lies on the retained original face. -/
public theorem onFace (saved : RayExit box origin direction) :
    (box.face saved.axis saved.upper).Contains saved.point :=
  (box.face_contains_iff saved.axis saved.upper saved.point).mpr ⟨saved.inside, saved.face_eq⟩

end RayExit

/-- An original lower or upper coordinate face. -/
private abbrev Wall := Fin 3 × Bool

/-- The distance in the selected outward coordinate from the origin to a wall. -/
private def wallGap (box : Box) (origin : Fin 3 → Rational) (wall : Wall) : Rational :=
  if wall.2 then (box.axis wall.1).upper - origin wall.1 else origin wall.1 - (box.axis wall.1).lower

/-- The signed outward component of a direction at a selected original wall. -/
private def wallSpeed (direction : Fin 3 → Rational) (wall : Wall) : Rational :=
  if wall.2 then direction wall.1 else -direction wall.1

/-- Every original wall has positive outward distance from a strictly interior origin. -/
private theorem wallGap_pos {box : Box} {origin : Fin 3 → Rational} (inside : box.StrictContains origin)
    (wall : Wall) : 0 < wallGap box origin wall := by
  obtain ⟨axis, side⟩ := wall
  cases side
  · exact Arithmetic.sub_pos_direct (inside axis).1
  · exact Arithmetic.sub_pos_direct (inside axis).2

/-- The six wall inequalities express the original box membership test on this ray. -/
private theorem wall_iff (box : Box) (origin direction : Fin 3 → Rational) (clock : Rational) :
    box.Contains (fun axis => origin axis + clock * direction axis) ↔
      ∀ wall, clock * wallSpeed direction wall ≤ wallGap box origin wall := by
  have equivalence (axis : Fin 3) :
      ((box.axis axis).lower ≤ origin axis + clock * direction axis ↔
        clock * -direction axis ≤ origin axis - (box.axis axis).lower) ∧
      (origin axis + clock * direction axis ≤ (box.axis axis).upper ↔
        clock * direction axis ≤ (box.axis axis).upper - origin axis) := by
    have lower : origin axis - (box.axis axis).lower - clock * -direction axis =
        origin axis + clock * direction axis - (box.axis axis).lower := by ring1
    have upper : (box.axis axis).upper - origin axis - clock * direction axis =
        (box.axis axis).upper - (origin axis + clock * direction axis) := by ring1
    constructor
    · constructor
      · exact fun h => Arithmetic.le_of_sub_nonneg_direct (lower.symm ▸ Arithmetic.sub_nonneg_direct h)
      · exact fun h => Arithmetic.le_of_sub_nonneg_direct (lower ▸ Arithmetic.sub_nonneg_direct h)
    · constructor
      · exact fun h => Arithmetic.le_of_sub_nonneg_direct (upper.symm ▸ Arithmetic.sub_nonneg_direct h)
      · exact fun h => Arithmetic.le_of_sub_nonneg_direct (upper ▸ Arithmetic.sub_nonneg_direct h)
  constructor
  · intro inside wall
    obtain ⟨axis, side⟩ := wall
    cases side
    · exact (equivalence axis).1.mp (inside axis).1
    · exact (equivalence axis).2.mp (inside axis).2
  · intro wall axis
    exact ⟨(equivalence axis).1.mpr (wall ⟨axis, false⟩), (equivalence axis).2.mpr (wall ⟨axis, true⟩)⟩

set_option genInjectivity false in
/-- One actual forward hit of an original coordinate wall. -/
private structure WallHit (box : Box) (origin direction : Fin 3 → Rational) where
  /-- The selected actual lower or upper face. -/
  wall : Wall
  /-- The positive clock of this directed wall hit. -/
  clock : Rational
  /-- The clock lies forward of the original origin. -/
  positive : 0 < clock
  /-- The direction moves toward this wall. -/
  toward : 0 < wallSpeed direction wall
  /-- The travelling distance along this wall coordinate is exact. -/
  reaches : clock * wallSpeed direction wall = wallGap box origin wall

/-- Exact forward intersection with a wall the ray approaches. -/
private def hitWall (box : Box) (origin direction : Fin 3 → Rational) (inside : box.StrictContains origin)
    (wall : Wall) (toward : 0 < wallSpeed direction wall) : WallHit box origin direction :=
  ⟨wall, wallGap box origin wall / wallSpeed direction wall, Field.div_pos_direct (wallGap_pos inside wall) toward,
    toward, Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ toward.ne'⟩

/-- Enumerate every original axis with its two wall sides. -/
private def walls : List Wall := (List.ofFn (fun axis : Fin 3 => [(axis, false), (axis, true)])).flatten

/-- Every named wall is in the original enumeration. -/
private theorem wall_mem (wall : Wall) : wall ∈ walls := by
  obtain ⟨axis, side⟩ := wall
  have both : [(axis, false), (axis, true)] ∈ List.ofFn (fun axis : Fin 3 => [(axis, false), (axis, true)]) :=
    OfFn.Basic.mem_ofFn.mpr ⟨axis, rfl⟩
  cases side
  · exact mem_flatten_of_mem both List.mem_cons_self
  · exact mem_flatten_of_mem both (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Limit the forward interval at one original wall, retaining the earlier actual wall hit. -/
private def limitWall {box : Box} {origin direction : Fin 3 → Rational} (inside : box.StrictContains origin)
    (prior : WallHit box origin direction) (wall : Wall) :
    { hit : WallHit box origin direction // hit.clock ≤ prior.clock ∧
      ∀ time, 0 ≤ time → time ≤ hit.clock → time * wallSpeed direction wall ≤ wallGap box origin wall } := by
  by_cases toward : 0 < wallSpeed direction wall
  · let next := hitWall box origin direction inside wall toward
    if earlier : next.clock ≤ prior.clock then
      exact ⟨next, earlier, fun time _ bound => (Field.le_div_iff_pos toward).mp bound⟩
    else
      have before := (Arithmetic.lt_of_not_ge_direct earlier).le
      exact ⟨prior, Basic.le_refl _, fun time _ bound => (Field.le_div_iff_pos toward).mp (bound.trans before)⟩
  · refine ⟨prior, Basic.le_refl _, fun time nonnegative _ => ?_⟩
    have nonpositive := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.le_of_not_gt_direct toward) nonnegative
    rw [mul_zero] at nonpositive
    exact nonpositive.trans (wallGap_pos inside wall).le

/-- Intersect the six finite wall restrictions without losing the wall of the earliest hit. -/
private def limitWalls {box : Box} {origin direction : Fin 3 → Rational} (inside : box.StrictContains origin) :
    (prior : WallHit box origin direction) → (remaining : List Wall) →
      { hit : WallHit box origin direction // hit.clock ≤ prior.clock ∧
        ∀ wall ∈ remaining, ∀ time, 0 ≤ time → time ≤ hit.clock →
          time * wallSpeed direction wall ≤ wallGap box origin wall }
  | prior, [] => ⟨prior, Basic.le_refl _, fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | prior, wall :: tail =>
    let trimmed := limitWall inside prior wall
    let finish := limitWalls inside trimmed.val tail
    ⟨finish.val, finish.property.1.trans trimmed.property.1, fun requested member time nonnegative bound => by
      rcases Membership.mem_cons.mp member with same | rest
      · cases same
        exact trimmed.property.2 time nonnegative (bound.trans finish.property.1)
      · exact finish.property.2 requested rest time nonnegative bound⟩

/-- The first hit reads the original limiting coordinate, including ties between faces. -/
private theorem wallHit_read {box : Box} {origin direction : Fin 3 → Rational} (hit : WallHit box origin direction) :
    origin hit.wall.1 + hit.clock * direction hit.wall.1 = box.endpoint hit.wall.1 hit.wall.2 := by
  cases hit with
  | mk wall clock positive toward reaches =>
    obtain ⟨axis, side⟩ := wall
    cases side
    · change clock * -direction axis = origin axis - (box.axis axis).lower at reaches
      rw [box.endpoint_lower]
      calc
        _ = origin axis - clock * -direction axis := by ring1
        _ = _ := by rw [reaches]; ring1
    · change clock * direction axis = (box.axis axis).upper - origin axis at reaches
      rw [box.endpoint_upper, reaches]
      ring1

/-- Intersect all six walls using one known forward wall hit. -/
private def exitFromHit {box : Box} {origin direction : Fin 3 → Rational} (inside : box.StrictContains origin)
    (first : WallHit box origin direction) : RayExit box origin direction := by
  let checked := limitWalls inside first walls
  let hit := checked.val
  refine ⟨hit.clock, hit.positive, hit.wall.1, hit.wall.2, wallHit_read hit, fun time nonnegative => ?_⟩
  constructor
  · intro contained
    have all := (wall_iff box origin direction time).mp contained
    exact Arithmetic.le_of_mul_le_mul_right_direct
      ((all hit.wall).trans_eq hit.reaches.symm) hit.toward
  · intro bound
    exact (wall_iff box origin direction time).mpr fun wall =>
      checked.property.2 wall (wall_mem wall) time nonnegative bound

set_option genInjectivity false in
/-- A direction is stationary or reaches a checked first original box wall. -/
public inductive RayExitCheck (box : Box) (origin direction : Fin 3 → Rational) where
  /-- All actual direction coordinates are zero. -/
  | stationary (zero : ∀ axis, direction axis = 0)
  /-- The actual forward ray reaches the retained first boundary point. -/
  | exited (saved : RayExit box origin direction)

/-- Find the exact forward box exit of a ray with strictly interior origin.

The first nonzero coordinate supplies a forward hit. Intersecting all
six original wall restrictions finds a first exit, retaining an actual
original limiting face even when several walls attain the same clock.
-/
public def inspectRayExit (box : Box) (origin direction : Fin 3 → Rational)
    (inside : box.StrictContains origin) : RayExitCheck box origin direction := by
  match Check.check (fun axis => direction axis = 0) with
  | .valid zero => exact .stationary zero
  | .invalid axis nonzero =>
    if positive : 0 < direction axis then
      exact .exited (exitFromHit inside (hitWall box origin direction inside ⟨axis, true⟩ positive))
    else
      have nonpositive := Arithmetic.le_of_not_gt_direct positive
      have negative : direction axis < 0 := ⟨nonpositive, fun reverse =>
        nonzero (Basic.le_antisymm _ _ nonpositive reverse)⟩
      have toward : 0 < -direction axis := by
        simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct negative
      exact .exited (exitFromHit inside (hitWall box origin direction inside ⟨axis, false⟩ toward))

end Purelib.Geometry.Space.Box
