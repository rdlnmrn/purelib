module

public import Purelib.Geometry.Space.Metric
public import Purelib.Geometry.Space.Tetrahedron.Fiber
public import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Separating planes of two tetrahedra

A plane is supplied at the two original vertex families. The signed
vertex heights bound the two affine images. If the images share a point,
every vertex strictly away from the plane has zero weight in that point.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct mul_nonneg_direct)
open Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

namespace Barycentric

/-- Compare affine readings on the same original nonnegative weights. -/
private theorem affine_le (point : Barycentric) {first last : Fin 4 → Rational}
    (ordered : ∀ index, first index ≤ last index) : point.affine first ≤ point.affine last :=
  sumFin_le (fun index => mul_le_mul_of_nonneg_left_direct (ordered index) (point.nonnegative index))

/-- The affine reading of the constant zero is zero. -/
private theorem affine_zero (point : Barycentric) : point.affine (fun _ => 0) = 0 := by
  unfold affine
  rw [sumFin_mul_right, mul_zero]

/-- Negating the original vertex heights negates their affine reading. -/
private theorem affine_neg (point : Barycentric) (values : Fin 4 → Rational) :
    point.affine (fun index => -values index) = -point.affine values := by
  unfold affine
  calc
    _ = sumFin (fun index => -(point.weight index * values index)) :=
      sumFin_congr (fun _ => by ring1)
    _ = _ := sumFin_neg _

/-- A strictly positive entry at affine level zero has zero weight if all entries are nonnegative. -/
public theorem weight_zero_of_affine_zero (point : Barycentric) (values : Fin 4 → Rational)
    (nonnegative : ∀ index, 0 ≤ values index) (zero : point.affine values = 0)
    (index : Fin 4) (positive : 0 < values index) : point.weight index = 0 := by
  have product (vertex : Fin 4) : 0 ≤ point.weight vertex * values vertex :=
    mul_nonneg_direct (point.nonnegative vertex) (nonnegative vertex)
  have bounded : point.weight index * values index ≤ point.affine values :=
    weight_le_sum _ product index
  rw [zero] at bounded
  have productZero := Fraction.Order.Basic.le_antisymm _ _ bounded (product index)
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  calc
    _ = 0 := productZero
    _ = 0 * values index := by ring1

/-- The actual affine plane value at a tetrahedral point is its affine vertex reading. -/
public theorem planeValue (point : Barycentric) (vertices : Fin 4 → Vector3 Rational)
    (plane : Plane3 Rational) :
    plane.normal.dot (point.position vertices) + plane.constant =
      point.affine (fun index => plane.normal.dot (vertices index) + plane.constant) := by
  let n := plane.normal
  let c := plane.constant
  have coordinate (component : Rational) (select : Vector3 Rational → Rational) :
      sumFin (fun index => point.weight index * (component * select (vertices index))) =
        component * point.affine (fun index => select (vertices index)) := by
    calc
      _ = sumFin (fun index => component * (point.weight index * select (vertices index))) :=
        sumFin_congr (fun _ => by ring1)
      _ = _ := sumFin_mul_left _ _
  unfold Vector3.dot position
  symm
  calc
    _ = sumFin (fun index => point.weight index * (n.t * (vertices index).t) +
          point.weight index * (n.r * (vertices index).r) +
          point.weight index * (n.s * (vertices index).s) + point.weight index * c) :=
      sumFin_congr (fun _ => by ring1)
    _ = _ := by
      rw [sumFin_add, sumFin_add, sumFin_add,
        coordinate n.t Vector3.t, coordinate n.r Vector3.r, coordinate n.s Vector3.s,
        sumFin_mul_right point.weight c, point.total, one_mul]

end Barycentric

set_option genInjectivity false in
/-- An original separating plane and its exact two halfspace checks on the original vertices. -/
public structure Separation (first last : Fin 4 → Vector3 Rational) where
  /-- The original affine plane. -/
  plane : Plane3 Rational
  /-- The first tetrahedron's vertices lie on the nonpositive side. -/
  below : ∀ index, plane.normal.dot (first index) + plane.constant ≤ 0
  /-- The last tetrahedron's vertices lie on the nonnegative side. -/
  above : ∀ index, 0 ≤ plane.normal.dot (last index) + plane.constant

namespace Separation

variable {first last : Fin 4 → Vector3 Rational}

set_option genInjectivity false in
/-- The exact result of checking one submitted plane against two original tetrahedra. -/
public inductive Outcome (first last : Fin 4 → Vector3 Rational) (plane : Plane3 Rational) where
  /-- The checked record keeps the submitted plane and both original families. -/
  | certified (separation : Separation first last) (plane_eq : separation.plane = plane)
  /-- An original first vertex violates its nonpositive comparison. -/
  | firstVertex (index : Fin 4) (violates : ¬ plane.normal.dot (first index) + plane.constant ≤ 0)
  /-- An original last vertex violates its nonnegative comparison. -/
  | lastVertex (index : Fin 4) (violates : ¬ 0 ≤ plane.normal.dot (last index) + plane.constant)

namespace Outcome

/-- The original vertex comparisons have all been verified. -/
@[expose] public def Accepted {plane : Plane3 Rational} : Outcome first last plane → Prop
  | .certified _ _ => True
  | .firstVertex _ _ => False
  | .lastVertex _ _ => False

/-- Decide acceptance from the retained outcome. -/
public instance {plane : Plane3 Rational} (outcome : Outcome first last plane) : Decidable outcome.Accepted := by
  cases outcome
  · exact isTrue True.intro
  · exact isFalse id
  · exact isFalse id

/-- Read the checked plane and its exact submitted identity from an accepted outcome. -/
public def checkedPlane {plane : Plane3 Rational} (outcome : Outcome first last plane)
    (accepted : outcome.Accepted) : { separation : Separation first last // separation.plane = plane } :=
  match outcome with
  | .certified separation same => ⟨separation, same⟩
  | .firstVertex _ _ => False.elim accepted
  | .lastVertex _ _ => False.elim accepted

end Outcome

/-- Check every original vertex of both submitted tetrahedra against the same plane. -/
@[expose] public def check (first last : Fin 4 → Vector3 Rational) (plane : Plane3 Rational) :
    Outcome first last plane :=
  match Purelib.Data.Fin.Check.check (fun index => plane.normal.dot (first index) + plane.constant ≤ 0) with
  | .invalid index violates => .firstVertex index violates
  | .valid below =>
      match Purelib.Data.Fin.Check.check (fun index => 0 ≤ plane.normal.dot (last index) + plane.constant) with
      | .invalid index violates => .lastVertex index violates
      | .valid above => .certified ⟨plane, below, above⟩ rfl

/-- Exact signs on both original vertex families imply acceptance of the actual plane check. -/
public theorem check_accepted (plane : Plane3 Rational)
    (below : ∀ index, plane.normal.dot (first index) + plane.constant ≤ 0)
    (above : ∀ index, 0 ≤ plane.normal.dot (last index) + plane.constant) :
    (check first last plane).Accepted := by
  unfold check
  cases readsFirst : Purelib.Data.Fin.Check.check
      (fun index => plane.normal.dot (first index) + plane.constant ≤ 0) with
  | invalid index violated => exact (violated (below index)).elim
  | valid firstSigns =>
    cases readsLast : Purelib.Data.Fin.Check.check
        (fun index => 0 ≤ plane.normal.dot (last index) + plane.constant) with
    | invalid index violated => exact (violated (above index)).elim
    | valid lastSigns => exact True.intro

/-- A spatial point represented in both original tetrahedra is on the separating plane. -/
public theorem planeValue_eq_zero (separation : Separation first last) {left right : Barycentric}
    (common : left.position first = right.position last) :
    separation.plane.normal.dot (left.position first) + separation.plane.constant = 0 := by
  let plane := separation.plane
  have below := left.affine_le separation.below
  have above := right.affine_le separation.above
  rw [left.affine_zero, ← left.planeValue first plane] at below
  rw [right.affine_zero, ← right.planeValue last plane, ← common] at above
  exact Fraction.Order.Basic.le_antisymm _ _ below above

/-- An original first vertex strictly below the plane has zero weight at a shared point. -/
public theorem firstWeight_eq_zero (separation : Separation first last) {left right : Barycentric}
    (common : left.position first = right.position last) (index : Fin 4)
    (strict : separation.plane.normal.dot (first index) + separation.plane.constant < 0) :
    left.weight index = 0 := by
  let plane := separation.plane
  let values := fun vertex => plane.normal.dot (first vertex) + plane.constant
  have zero : left.affine values = 0 := (left.planeValue first plane).symm.trans
    (separation.planeValue_eq_zero common)
  apply left.weight_zero_of_affine_zero (fun vertex => -values vertex) _ _ index _
  · intro vertex
    have reverse := Fraction.Order.Arithmetic.neg_le_neg_direct (separation.below vertex)
    rw [show -(0 : Rational) = 0 by ring1] at reverse
    exact reverse
  · rw [left.affine_neg, zero]
    ring1
  · have reverse := Fraction.Order.Arithmetic.neg_lt_neg_direct strict
    rw [show -(0 : Rational) = 0 by ring1] at reverse
    exact reverse

/-- An original last vertex strictly above the plane has zero weight at a shared point. -/
public theorem lastWeight_eq_zero (separation : Separation first last) {left right : Barycentric}
    (common : left.position first = right.position last) (index : Fin 4)
    (strict : 0 < separation.plane.normal.dot (last index) + separation.plane.constant) :
    right.weight index = 0 := by
  let plane := separation.plane
  have zero := separation.planeValue_eq_zero common
  rw [common, right.planeValue last plane] at zero
  exact right.weight_zero_of_affine_zero _ separation.above zero index strict

end Separation

end Purelib.Geometry.Space.Tetrahedron
