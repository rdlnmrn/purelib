module

public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Geometry.Space.Metric
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact roots of affine levels on original paired edges -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Read the original affine plane value at a spatial point. -/
@[expose] public def level (plane : Plane3 Rational) (point : Vector3 Rational) : Rational :=
  plane.normal.dot point + plane.constant

/-- Read the affine edge between the two actual spatial endpoints at the supplied clock. -/
@[expose] public def segmentPoint (first last : Vector3 Rational) (time : Rational) : Vector3 Rational :=
  (Vector3.scale (1 - time) first).add (Vector3.scale time last)

/-- At clock zero the exact affine edge reads its original first point. -/
public theorem segmentPoint_start (first last : Vector3 Rational) : segmentPoint first last 0 = first := by
  unfold segmentPoint
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale] <;> ring1

/-- At clock one the exact affine edge reads its original last point. -/
public theorem segmentPoint_finish (first last : Vector3 Rational) : segmentPoint first last 1 = last := by
  unfold segmentPoint
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale] <;> ring1

/-- The affine plane value along the same spatial edge interpolates its original endpoint levels. -/
public theorem level_segment (plane : Plane3 Rational) (first last : Vector3 Rational) (clock : Rational) :
    level plane (segmentPoint first last clock) =
      level plane first + clock * (level plane last - level plane first) := by
  unfold level segmentPoint
  rw [Vector3.dot_add_right, Vector3.dot_scale_right, Vector3.dot_scale_right]
  ring1

/-- Distinct endpoint levels give a nonzero affine change. -/
public theorem rise_ne {first last : Rational} (different : first ≠ last) : last - first ≠ 0 := by
  intro zero
  exact different (by
    calc
      first = (last - first) + first := by rw [zero]; ring1
      _ = last := by ring1)

/-- Two rational levels belong to a common closed halfspace of zero. -/
public abbrev SameClosedSide (first last : Rational) : Prop :=
  (0 ≤ first ∧ 0 ≤ last) ∨ (first ≤ 0 ∧ last ≤ 0)

/-- Swapping the endpoints retains their common closed halfspace. -/
public theorem SameClosedSide.symm {first last : Rational} (fits : SameClosedSide first last) :
    SameClosedSide last first :=
  fits.elim (fun above => .inl ⟨above.2, above.1⟩) (fun below => .inr ⟨below.2, below.1⟩)

/-- Zero lies on the boundary of either closed halfspace containing the other level. -/
public theorem SameClosedSide.zero (last : Rational) : SameClosedSide 0 last := by
  rcases Basic.le_total 0 last with above | below
  · exact .inl ⟨Basic.le_refl 0, above⟩
  · exact .inr ⟨Basic.le_refl 0, below⟩

/-- Equal endpoint levels lie in the same closed halfspace. -/
public theorem SameClosedSide.of_eq {first last : Rational} (equal : first = last) : SameClosedSide first last := by
  cases equal
  rcases Basic.le_total 0 first with above | below
  · exact .inl ⟨above, above⟩
  · exact .inr ⟨below, below⟩

/-- A zero from strictly negative to strictly positive levels has an interior clock. -/
private theorem clock_inside {first last clock : Rational} (negative : first < 0) (positive : 0 < last)
    (root : first + clock * (last - first) = 0) : 0 < clock ∧ clock < 1 := by
  have rise : 0 < last - first := Arithmetic.sub_pos_direct (negative.trans positive)
  have product : clock * (last - first) = 0 - first := by
    calc
      _ = (first + clock * (last - first)) - first := by ring1
      _ = _ := by rw [root]
  constructor
  · apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := last - first) _ rise
    rw [zero_mul, product]
    exact Arithmetic.sub_pos_direct negative
  · apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := last - first) _ rise
    rw [one_mul, product]
    exact Arithmetic.sub_lt_sub_right_direct positive first

/-- If an exact affine root is outside the open unit clock interval, the endpoints share a closed halfspace.

Strictly opposite levels force a strict interior clock in either direction. A zero endpoint is
allowed in the same closed halfspace as the other endpoint.
-/
public theorem SameClosedSide.of_root_outside {first last clock : Rational}
    (root : first + clock * (last - first) = 0) (outside : ¬ (0 < clock ∧ clock < 1)) :
    SameClosedSide first last := by
  if firstAbove : 0 ≤ first then
    if lastAbove : 0 ≤ last then
      exact .inl ⟨firstAbove, lastAbove⟩
    else if firstBelow : first ≤ 0 then
      exact .inr ⟨firstBelow, (Arithmetic.lt_of_not_ge_direct lastAbove).le⟩
    else
      have reverse : last + (1 - clock) * (first - last) = 0 := by
        calc
          _ = first + clock * (last - first) := by ring1
          _ = 0 := root
      have inside := clock_inside (Arithmetic.lt_of_not_ge_direct lastAbove)
        (Arithmetic.lt_of_not_ge_direct firstBelow) reverse
      have reflected : 1 - (1 - clock) = clock := by ring1
      have lower : 0 < clock := by
        calc
          _ = 1 - 1 := by ring1
          _ < 1 - (1 - clock) := Arithmetic.sub_lt_sub_left_direct inside.2 1
          _ = clock := reflected
      have upper : clock < 1 := by
        calc
          _ = 1 - (1 - clock) := reflected.symm
          _ < 1 - 0 := Arithmetic.sub_lt_sub_left_direct inside.1 1
          _ = 1 := by ring1
      exact (outside ⟨lower, upper⟩).elim
  else
    have firstBelow := Arithmetic.lt_of_not_ge_direct firstAbove
    if lastBelow : last ≤ 0 then
      exact .inr ⟨firstBelow.le, lastBelow⟩
    else
      exact (outside (clock_inside firstBelow (Arithmetic.lt_of_not_ge_direct lastBelow) root)).elim

set_option genInjectivity false in
/-- The exact root classification of a level interpolated between two supplied endpoints. -/
public inductive EdgeRoot (first last : Rational) where
  /-- The level is constant, so there is no unique interior crossing to insert. -/
  | constant (same : first = last)
  /-- The exact nonconstant root is on or outside the two endpoints. -/
  | outside (clock : Rational) (different : first ≠ last) (zero : first + clock * (last - first) = 0)
      (missing : ¬ (0 < clock ∧ clock < 1))
  /-- The unique nonconstant root lies strictly inside the original edge. -/
  | crossing (clock : Rational) (inside : 0 < clock ∧ clock < 1)
      (different : first ≠ last) (zero : first + clock * (last - first) = 0)

/-- Compute the exact original root and request a split only for a strictly interior crossing. -/
public def checkEdgeRoot (first last : Rational) : EdgeRoot first last := by
  if equal : first = last then
    exact .constant equal
  else
    let rise := last - first
    let clock := (-first) / rise
    have zero : first + clock * rise = 0 := by
      rw [show clock * rise = -first from Fraction.Field.div_mul_cancel_of_ne _ _ (rise_ne equal)]
      ring1
    if inside : 0 < clock ∧ clock < 1 then
      exact .crossing clock inside equal zero
    else
      exact .outside clock equal zero inside

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
