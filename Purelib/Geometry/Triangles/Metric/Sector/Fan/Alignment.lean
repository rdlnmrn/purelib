module

public import Purelib.Geometry.Triangles.Metric.Refinement
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Plane.Sector.Dissection
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Checked ray alignment and cut ownership for a retained sector fan -/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane
open Point.Determinant (positionDeterminant linear_basis)
open Point.Vector (scale)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Data.Fin (Check)

/-- The positive gate in the current sector's own basis computes the exact join factor. -/
def joinFactor {form : Gram Rational} (current next : Sector form) : Rational :=
  positionDeterminant current.corner.left next.corner.left /
    positionDeterminant current.corner.left current.corner.right

/-- A zero join determinant and positive basis gate prove the exact positive ray rescaling. -/
theorem joinFactor_of_rays {form : Gram Rational} (current next : Sector form)
    (line : positionDeterminant current.corner.right next.corner.left = 0)
    (gate : 0 < positionDeterminant current.corner.left next.corner.left) :
    0 < current.joinFactor next ∧
      next.corner.left = scale (current.joinFactor next) current.corner.right := by
  let first := current.corner.left
  let last := current.corner.right
  let vector := next.corner.left
  let determinant := positionDeterminant first last
  let numerator := positionDeterminant first vector
  have oriented := current.corner.oriented
  rw [current.corner.turn_eq] at oriented
  have positive : 0 < determinant := oriented
  refine ⟨Field.div_pos_direct gate positive, ?_⟩
  have reverse : positionDeterminant vector last = 0 := by
    calc
      _ = -(positionDeterminant last vector) := by dsimp only [positionDeterminant]; ring1
      _ = 0 := by rw [show positionDeterminant last vector = 0 from line]; ring1
  have x : determinant * vector.x = last.x * numerator := by
    have read := linear_basis first last (⟨1, 0⟩ : Point Rational) vector
    rw [reverse] at read
    simpa only [one_mul, zero_mul, mul_zero, add_zero, zero_add] using read
  have y : determinant * vector.y = last.y * numerator := by
    have read := linear_basis first last (⟨0, 1⟩ : Point Rational) vector
    rw [reverse] at read
    simpa only [one_mul, zero_mul, mul_zero, add_zero, zero_add] using read
  have recover := Fraction.Field.div_mul_cancel_of_ne numerator determinant positive.ne'
  apply Point.ext
  · change vector.x = (numerator / determinant) * last.x
    apply Fraction.mul_left_cancel_of_nonzero positive.ne'
    calc
      _ = last.x * numerator := x
      _ = last.x * ((numerator / determinant) * determinant) := congrArg (last.x * ·) recover.symm
      _ = _ := by ring1
  · change vector.y = (numerator / determinant) * last.y
    apply Fraction.mul_left_cancel_of_nonzero positive.ne'
    calc
      _ = last.y * numerator := y
      _ = last.y * ((numerator / determinant) * determinant) := congrArg (last.y * ·) recover.symm
      _ = _ := by ring1

/-- The exact rational predicates for the original join and ownership of the first left ray. -/
@[expose] def FanRayChecks {form : Gram Rational} {size : Nat} (sectors : Fin size → Sector form)
    (next : Fin size → Fin size) (first index : Fin size) : Prop :=
  let current := (sectors index).corner
  let following := (sectors (next index)).corner
  positionDeterminant current.right following.left = 0 ∧
    0 < positionDeterminant current.left following.left ∧
    ((sectors index).Contains (sectors first).corner.left → index = first)

/-- Decide the retained join and cut conditions exactly on rational coordinates. -/
instance {form : Gram Rational} {size : Nat} (sectors : Fin size → Sector form) (next : Fin size → Fin size)
    (first index : Fin size) : Decidable (FanRayChecks sectors next first index) := by
  unfold FanRayChecks Contains Plane.Sector.Contains
  infer_instance

set_option genInjectivity false in
/-- The exact geometric condition violated at one original sector index.

The two join rays belong to the actual next occurrence. A repeated cut
retains the same canonical cut ray and proof that its other owner is distinct.
-/
inductive FanRayFailure {form : Gram Rational} {size : Nat} (sectors : Fin size → Sector form)
    (next : Fin size → Fin size) (first index : Fin size)
  /-- The original joined rays have nonzero determinant. -/
  | notCollinear (distinct : positionDeterminant (sectors index).corner.right
      (sectors (next index)).corner.left ≠ 0)
  /-- The aligned endpoint has a nonpositive projected factor. -/
  | notPositive (outside : ¬ 0 < positionDeterminant (sectors index).corner.left
      (sectors (next index)).corner.left)
  /-- Different original sectors own the same half-open cut ray. -/
  | repeatedCut (different : index ≠ first) (inside : (sectors index).Contains (sectors first).corner.left)

/-- Recover the precise obstructions from the failed predicate on the original row. -/
private def fanRayFailure {form : Gram Rational} {size : Nat} (sectors : Fin size → Sector form)
    (next : Fin size → Fin size) (first index : Fin size)
    (failure : ¬ FanRayChecks sectors next first index) :
    FanRayFailure sectors next first index := by
  by_cases line : positionDeterminant (sectors index).corner.right (sectors (next index)).corner.left = 0
  · by_cases gate : 0 < positionDeterminant (sectors index).corner.left (sectors (next index)).corner.left
    · let cut := (sectors first).corner.left
      have decideInside : Decidable ((sectors index).Contains cut) := by
        unfold Contains Plane.Sector.Contains
        infer_instance
      let := decideInside
      by_cases inside : (sectors index).Contains cut
      · exact .repeatedCut (fun same => failure ⟨line, gate, fun _ => same⟩) inside
      · exact False.elim (failure ⟨line, gate, fun other => False.elim (inside other)⟩)
    · exact .notPositive gate
  · exact .notCollinear line

set_option genInjectivity false in
/-- A finite exact comparison of the original cyclic sector rays and their selected cut.

Success covers all original rows. Failure retains the first original index
whose exact join or cut predicate fails, together with its violated condition.
-/
inductive FanRayCheck {form : Gram Rational} {size : Nat} (sectors : Fin size → Sector form)
    (next : Fin size → Fin size) (first : Fin size)
  /-- Every original row passes its exact geometric checks. -/
  | valid (checked : ∀ index, FanRayChecks sectors next first index)
  /-- The original index and violated exact geometric condition. -/
  | invalid (index : Fin size) (failure : FanRayFailure sectors next first index)

/-- Check the exact rational predicates once in the original bounded row order. -/
def checkFanRays {form : Gram Rational} {size : Nat} (sectors : Fin size → Sector form)
    (next : Fin size → Fin size) (first : Fin size) : FanRayCheck sectors next first :=
  match Check.check (FanRayChecks sectors next first) with
  | .valid checked => .valid checked
  | .invalid index obstruction => .invalid index (fanRayFailure sectors next first index obstruction)

/-- A passed finite check supplies the geometric hypotheses of the affine fan cutoff.

Every positive factor acts on the actual right ray of its retained sector.
The selected first left ray is nonzero and lies in exactly its own half-open
sector. The original chronological next map is kept as an input.
-/
theorem fanRays_of_checks {form : Gram Rational} {size : Nat} (sectors : Fin size → Sector form)
    (next : Fin size → Fin size) (first : Fin size)
    (checked : ∀ index, FanRayChecks sectors next first index) :
    (∀ index, 0 < (sectors index).joinFactor (sectors (next index))) ∧
    (∀ index, (sectors (next index)).corner.left =
      scale ((sectors index).joinFactor (sectors (next index))) (sectors index).corner.right) ∧
    (sectors first).corner.left ≠ ⟨0, 0⟩ ∧
    (sectors first).Contains (sectors first).corner.left ∧
    (∀ index, (sectors index).Contains (sectors first).corner.left → index = first) := by
  have joined (index : Fin size) :=
    (sectors index).joinFactor_of_rays (sectors (next index)) (checked index).1 (checked index).2.1
  refine ⟨fun index => (joined index).1, fun index => (joined index).2, (sectors first).corner.vectors_nonzero.1,
    ?_, fun index => (checked index).2.2⟩
  let corner := (sectors first).corner
  have oriented := corner.oriented
  rw [corner.turn_eq] at oriented
  refine ⟨?_, oriented⟩
  exact (show positionDeterminant corner.left corner.left = 0 by
    dsimp only [positionDeterminant]
    ring1).symm ▸ le_rfl

end Purelib.Geometry.Triangles.Metric.Sector
