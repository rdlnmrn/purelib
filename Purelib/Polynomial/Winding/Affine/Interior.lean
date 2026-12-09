module

import Purelib.Polynomial.Winding.Affine.HalfPlane
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Polynomial.Clearance.Box.Boundary.Basic
public import Purelib.Polynomial.Winding.Box.Basic
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! Nonzero finite winding of a boundary-clear translated coordinate places
its same exact zero in the strict interior of the original rational box.
The four half-plane calculations and boundary exclusion concern that one
original coefficient table and box throughout.
-/

public section

namespace Purelib.Polynomial.Winding.Affine.Interior

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)

/-- Nonzero affine winding places the translated zero in the original closed box.

Each failed coordinate bound would put the same factor in one of the
four strict rational half-planes, where its original winding is zero.
-/
private theorem contains_of_winding_ne_zero (root : Canonical) {box : Box}
    (proper : box.Proper) (clearance : BoundaryClearance (Translated.translatedCoordinate root) box)
    (nonzero : Box.Basic.quadrupledBoxWinding (Translated.translatedCoordinate root) box ≠ 0) :
    box.Contains root := by
  have left : box.xLower ≤ root.re :=
    Fraction.Order.Arithmetic.le_of_not_gt_direct
      (fun outside => nonzero (HalfPlane.factor_winding_zero_of_left root proper clearance outside))
  have right : root.re ≤ box.xUpper :=
    Fraction.Order.Arithmetic.le_of_not_gt_direct
      (fun outside => nonzero (HalfPlane.factor_winding_zero_of_right root proper clearance outside))
  have below : box.yLower ≤ root.im :=
    Fraction.Order.Arithmetic.le_of_not_gt_direct
      (fun outside => nonzero (HalfPlane.factor_winding_zero_of_below root proper clearance outside))
  have above : root.im ≤ box.yUpper :=
    Fraction.Order.Arithmetic.le_of_not_gt_direct
      (fun outside => nonzero (HalfPlane.factor_winding_zero_of_above root proper clearance outside))
  exact ⟨left, right, below, above⟩

/-- A boundary-clear translated factor with nonzero winding has its zero strictly inside the same box.

The original half-plane winding laws first give closed containment.
The same boundary clearance then excludes all four equalities at the
exact zero, so no completed root or argument-principle certificate is used.
-/
theorem strictContains_of_winding_ne_zero (root : Canonical) {box : Box}
    (proper : box.Proper) (clearance : BoundaryClearance (Translated.translatedCoordinate root) box)
    (nonzero : Box.Basic.quadrupledBoxWinding (Translated.translatedCoordinate root) box ≠ 0) :
    box.StrictContains root := by
  have inside := contains_of_winding_ne_zero root proper clearance nonzero
  have away (side : root.re = box.xLower ∨ root.re = box.xUpper ∨
      root.im = box.yLower ∨ root.im = box.yUpper) : False :=
    clearance.eval_ne_zero ⟨inside, side⟩
      ((Translated.translatedCoordinate_eval root root).trans (Gaussian.Basic.sub_self root))
  exact ⟨⟨inside.1, fun reverse =>
      away (Or.inl (Fraction.Order.Basic.le_antisymm _ _ reverse inside.1))⟩,
    ⟨inside.2.1, fun reverse =>
      away (Or.inr (Or.inl (Fraction.Order.Basic.le_antisymm _ _ inside.2.1 reverse)))⟩,
    ⟨inside.2.2.1, fun reverse =>
      away (Or.inr (Or.inr (Or.inl (Fraction.Order.Basic.le_antisymm _ _ reverse inside.2.2.1))))⟩,
    ⟨inside.2.2.2, fun reverse =>
      away (Or.inr (Or.inr (Or.inr (Fraction.Order.Basic.le_antisymm _ _ inside.2.2.2 reverse))))⟩⟩

end Purelib.Polynomial.Winding.Affine.Interior
