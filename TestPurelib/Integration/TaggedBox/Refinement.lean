module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Direct refinement of actual tagged readings -/

namespace TestPurelib.Integration.TaggedBox.Refinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

/-- The original affine source has controlled variation from the unit-box anchor. -/
private theorem affine_anchor_oscillation :
    (Mesh.uniform Box.unit 0).Oscillates (fun point : Canonical => point.re) 1 := by
  intro point inside
  change 0 ≤ point.re ∧ point.re ≤ 1 ∧ 0 ≤ point.im ∧ point.im ≤ 1 at inside
  constructor
  · calc
      -(1 : Rational) ≤ 0 := by decide
      _ ≤ point.re := inside.1
      _ = point.re - 0 := by ring1
  · calc
      point.re - 0 = point.re := by ring1
      _ ≤ 1 := inside.2.1

/-- Adjacent original meshes pay their actual signed affine reading difference. -/
theorem affine_adjacent_payment :
    -(1 * Box.Content.boxContent Box.unit) ≤
        (Mesh.uniform Box.unit 1).reading (fun point : Canonical => point.re) -
          (Mesh.uniform Box.unit 0).reading (fun point : Canonical => point.re) ∧
      (Mesh.uniform Box.unit 1).reading (fun point : Canonical => point.re) -
          (Mesh.uniform Box.unit 0).reading (fun point : Canonical => point.re) ≤
        1 * Box.Content.boxContent Box.unit :=
  Mesh.uniform_adjacent_bounds Box.unit (fun point : Canonical => point.re) 0 1 affine_anchor_oscillation

/-- The once-refined source has a nonzero reading, so the payment does not identify the meshes. -/
theorem affine_refined_reading :
    (Mesh.uniform Box.unit 1).reading (fun point : Canonical => point.re) = (1 / 4 : Rational) := by
  decide

/-- The affine source has a genuine pairwise squared coordinate-distance estimate. -/
private theorem affine_difference (left right : Canonical) :
    (left.re - right.re) ^ 2 ≤
      1 * ((left.re - right.re) ^ 2 + (left.im - right.im) ^ 2) := by
  have nonnegative := Arithmetic.sq_nonneg_direct (left.im - right.im)
  calc
    _ = (left.re - right.re) ^ 2 + 0 := by ring1
    _ ≤ (left.re - right.re) ^ 2 + (left.im - right.im) ^ 2 :=
      Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative
    _ = _ := by ring1

/-- Every later actual affine mesh reading receives the root's geometric payment. -/
theorem affine_later_payment {earlier later : Nat} (ordered : earlier ≤ later) :
    ((Mesh.uniform Box.unit later).reading (fun point : Canonical => point.re) -
      (Mesh.uniform Box.unit earlier).reading (fun point : Canonical => point.re)) ^ 2 ≤
      quarterRadius
        (4 * (2 * Box.Content.boxContent Box.unit) ^ 2) earlier := by
  apply Mesh.uniform_later_reading_sq_le Box.unit (fun point : Canonical => point.re) 1 2
    (by decide) (by decide) (fun left right _ _ => affine_difference left right) ?_ ordered
  decide

end TestPurelib.Integration.TaggedBox.Refinement
