module

public import Purelib.Geometry.Triangles.Radial.Strip
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Payment
import Purelib.Geometry.Rational.Box.Variation
import Purelib.Data.Rat.Fraction.Field.Finite
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite area readings of a regular radial strip -/

public section

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Polynomial.Multivariate (Sparse Monomial)
open Purelib.Polynomial.Ascending.Rational.Integral (moment)

/-- The exact first-coordinate moment reads the two original radial endpoints and the original time width. -/
private theorem radialMoment_eq (box : Box) :
    Sparse.rectangleIntegral box (Sparse.atom 0) =
      ((box.xUpper ^ 2 - box.xLower ^ 2) / 2) * (box.yUpper - box.yLower) := by
  change 1 * (moment 1 box.xLower box.xUpper * moment 0 box.yLower box.yUpper) + 0 = _
  change 1 * (((box.xUpper ^ 2 - box.xLower ^ 2) / 2) *
    ((box.yUpper ^ 1 - box.yLower ^ 1) / 1)) + 0 = _
  rw [pow_one, pow_one, Purelib.Data.Rat.Fraction.Field.Finite.rational_div_one]
  ring1

/-- The actual unit-density source on each retained leaf varies by at most its squared diagonal. -/
private theorem radialMoment_paid (expressions : RationalMap.Expressions map) {root : Box} (mesh : Mesh root)
    (margin : Rational) (fine : mesh.Fine (margin ^ 2)) :
    mesh.Paid (pullbackDensity expressions (fun _ => 1)) (Sparse.atom 0) 0 (margin ^ 2) := by
  induction mesh with
  | @leaf box tag =>
    constructor
    · intro point _
      rw [pullbackDensity_eq, Sparse.eval_atom]
      change (point.re * 1 - point.re) ^ 2 ≤ 0
      exact (show (point.re * 1 - point.re) ^ 2 = 0 by ring1).le
    · intro point inside
      rw [pullbackDensity_eq, pullbackDensity_eq, mul_one, mul_one]
      exact (Box.real_sub_sq_le_diagonalSq inside tag.inside).trans fine
  | vertical _ _ left right leftIH rightIH =>
    exact ⟨leftIH fine.1, rightIH fine.2⟩
  | horizontal _ _ lower upper lowerIH upperIH =>
    exact ⟨lowerIH fine.1, upperIH fine.2⟩

/-- An arbitrary fine retained right-child mesh reads the actual regular radial area with a finite error.

The density is a nonzero physical constant. The exact radial determinant
reduces the source to the original scale atom. Polynomial moment
additivity pays the original tags, including those at the cut.
-/
theorem regularChild_moment_bounds (expressions : RationalMap.Expressions map)
    (cut : Rational) (inside : Box.unit.xLower ≤ cut ∧ cut ≤ Box.unit.xUpper)
    {mesh : Mesh (Box.unit.verticalRight cut inside)}
    (observed : Mesh.Observation mesh (pullbackDensity expressions (fun _ => 1)))
    {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    let exactArea := (1 - cut ^ 2) / 2
    let payment := 3 * margin * (1 - cut);
    -payment ≤ exactArea - observed.total ∧ exactArea - observed.total ≤ payment := by
  have square : 8 * (0 + margin ^ 2) ≤ (3 * margin) ^ 2 := by
    calc
      _ ≤ 8 * (0 + margin ^ 2) + margin ^ 2 := le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _)
      _ = _ := by ring1
  have bound := mesh.moment_error_bounds (pullbackDensity expressions (fun _ => 1))
    (Sparse.atom 0) 0 (margin ^ 2) (3 * margin) (Arithmetic.mul_nonneg_direct (by decide) nonnegative)
    square (radialMoment_paid expressions mesh margin fine)
  have area : Sparse.rectangleIntegral (Box.unit.verticalRight cut inside) (Sparse.atom 0) =
      (1 - cut ^ 2) / 2 := by
    rw [radialMoment_eq]
    change ((1 ^ 2 - cut ^ 2) / 2) * (1 - 0) = _
    rw [show (1 : Rational) ^ 2 = 1 by decide]
    ring1
  have content : Box.Content.boxContent (Box.unit.verticalRight cut inside) = 1 - cut := by
    change (1 - cut) * (1 - 0) = _
    ring1
  rw [area, content, ← observed.total_reading] at bound
  exact bound

end Purelib.Geometry.Triangles.Radial

end
