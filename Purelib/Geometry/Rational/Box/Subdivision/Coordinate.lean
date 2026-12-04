module

public import Purelib.Geometry.Rational.Box.Subdivision

/-! # Original child ownership for a rational coordinate cut -/

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- A coordinate cut retains its original parameter box and in-bounds coordinate.

The children retain the source coordinates on both closed boxes. The
first child owns a point on the cut when a single preimage is needed.
-/
public inductive CoordinateCut (box : Box) where
  /-- Split at a given first coordinate. -/
  | vertical (coordinate : Rational) (inside : box.xLower ≤ coordinate ∧ coordinate ≤ box.xUpper)
  /-- Split at a given second coordinate. -/
  | horizontal (coordinate : Rational) (inside : box.yLower ≤ coordinate ∧ coordinate ≤ box.yUpper)

namespace CoordinateCut

variable {box : Box}

/-- Read the exact original lower or upper coordinate box of the cut. -/
@[expose] public def child : CoordinateCut box → Fin 2 → Box
  | .vertical coordinate inside =>
    Fin.cases (box.verticalLeft coordinate inside) (fun _ => box.verticalRight coordinate inside)
  | .horizontal coordinate inside =>
    Fin.cases (box.horizontalLower coordinate inside) (fun _ => box.horizontalUpper coordinate inside)

/-- Either original child refines the parent in the same coordinates. -/
public theorem child_refines (cut : CoordinateCut box) (index : Fin 2) : (cut.child index).Refines box := by
  cases cut with
  | vertical coordinate inside =>
    exact Fin.cases (box.verticalLeft_refines coordinate inside)
      (fun _ => box.verticalRight_refines coordinate inside) index
  | horizontal coordinate inside =>
    exact Fin.cases (box.horizontalLower_refines coordinate inside)
      (fun _ => box.horizontalUpper_refines coordinate inside) index

/-- Select the exact original child box for a point in the parent.

The proof retains the original point with its original coordinates. Both
closed boxes contain points on the cut, where the first index is selected.
-/
public def locate (cut : CoordinateCut box) (point : Canonical) (within : box.Contains point) :
    {index : Fin 2 // (cut.child index).Contains point} :=
  match cut with
  | .vertical coordinate _ =>
    if first : point.re ≤ coordinate then
      ⟨0, within.1, first, within.2.2⟩
    else
      ⟨1, (Arithmetic.lt_of_not_ge_direct first).le, within.2⟩
  | .horizontal coordinate _ =>
    if first : point.im ≤ coordinate then
      ⟨0, within.1, within.2.1, within.2.2.1, first⟩
    else
      ⟨1, within.1, within.2.1, (Arithmetic.lt_of_not_ge_direct first).le, within.2.2.2⟩

/-- A strict child parameter is also strict in the original parent box. -/
public theorem child_strict_parent (cut : CoordinateCut box) (index : Fin 2) {point : Canonical}
    (inside : (cut.child index).StrictContains point) : box.StrictContains point := by
  have refines := cut.child_refines index
  exact ⟨refines.1.trans_lt inside.1, inside.2.1.trans_le refines.2.1,
    refines.2.2.1.trans_lt inside.2.2.1, inside.2.2.2.trans_le refines.2.2.2⟩

/-- A point strictly inside one of the two child boxes has a unique child index. -/
public theorem strict_index_unique (cut : CoordinateCut box) (point : Canonical)
    (first last : Fin 2) (left : (cut.child first).StrictContains point)
    (right : (cut.child last).StrictContains point) :
    first = last := by
  have disjoint (low : (cut.child 0).StrictContains point) (high : (cut.child 1).StrictContains point) : False := by
    cases cut with
    | vertical _ _ => exact lt_irrefl _ (high.1.trans low.2.1)
    | horizontal _ _ => exact lt_irrefl _ (high.2.2.1.trans low.2.2.2)
  revert left right
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) first
  · refine Fin.cases (fun _ _ => rfl) (Fin.cases ?_ (fun impossible => nomatch impossible)) last
    exact fun low high => (disjoint low high).elim
  · refine Fin.cases ?_ (Fin.cases (fun _ _ => rfl) (fun impossible => nomatch impossible)) last
    exact fun high low => (disjoint low high).elim

end CoordinateCut
end Purelib.Geometry.Rational.Box
