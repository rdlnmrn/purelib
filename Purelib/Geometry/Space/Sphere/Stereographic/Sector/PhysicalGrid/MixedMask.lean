module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Tactic.Ring

/-!
# Rational witnesses for mixed sector boxes

The candidates use the original box endpoints and its coordinatewise closest
point to the origin. A successful search retains the original box and quarter.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.MixedMask

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian

/-- Clamp zero to a closed interval using exact rational comparisons. -/
@[expose] def nearest (lower upper : Rational) : Rational :=
  if 0 < lower then lower else if upper < 0 then upper else 0

/-- The nearest coordinate belongs to its original ordered interval. -/
theorem nearest_inside {lower upper : Rational} (ordered : lower ≤ upper) :
    lower ≤ nearest lower upper ∧ nearest lower upper ≤ upper := by
  by_cases positive : 0 < lower
  · rw [nearest, ite_eq_left positive]
    exact ⟨le_rfl, ordered⟩
  · by_cases negative : upper < 0
    · rw [nearest, ite_eq_right positive, ite_eq_left negative]
      exact ⟨ordered, le_rfl⟩
    · rw [nearest, ite_eq_right positive, ite_eq_right negative]
      exact ⟨Arithmetic.le_of_not_gt_direct positive, Arithmetic.le_of_not_gt_direct negative⟩

/-- If an interval contains a nonnegative point, its nearest coordinate is nonnegative. -/
theorem nearest_nonnegative {lower upper value : Rational}
    (_below : lower ≤ value) (above : value ≤ upper) (sign : 0 ≤ value) :
    0 ≤ nearest lower upper := by
  by_cases positive : 0 < lower
  · rw [nearest, ite_eq_left positive]
    exact positive.le
  · by_cases negative : upper < 0
    · exact False.elim ((not_lt_of_ge (sign.trans above)) negative)
    · rw [nearest, ite_eq_right positive, ite_eq_right negative]

/-- If an interval contains a nonpositive point, its nearest coordinate is nonpositive. -/
theorem nearest_nonpositive {lower upper value : Rational}
    (below : lower ≤ value) (_above : value ≤ upper) (sign : value ≤ 0) :
    nearest lower upper ≤ 0 := by
  by_cases positive : 0 < lower
  · exact False.elim ((not_lt_of_ge (below.trans sign)) positive)
  · by_cases negative : upper < 0
    · rw [nearest, ite_eq_right positive, ite_eq_left negative]
      exact negative.le
    · rw [nearest, ite_eq_right positive, ite_eq_right negative]

/-- The nearest coordinate has no larger square than any point of the interval. -/
theorem nearest_square_le {lower upper value : Rational}
    (below : lower ≤ value) (above : value ≤ upper) :
    nearest lower upper ^ 2 ≤ value ^ 2 := by
  by_cases positive : 0 < lower
  · rw [nearest, ite_eq_left positive]
    exact Bounds.Square.sq_le_sq_of_nonneg below positive.le (positive.le.trans below)
  · by_cases negative : upper < 0
    · rw [nearest, ite_eq_right positive, ite_eq_left negative]
      have nonpositive : value ≤ 0 := above.trans negative.le
      have negValue : 0 ≤ -value := by
        have h := Arithmetic.neg_le_neg_direct nonpositive
        rw [show -(0 : Rational) = 0 by decide] at h
        exact h
      have negUpper : 0 ≤ -upper := by
        have h := Arithmetic.neg_le_neg_direct negative.le
        rw [show -(0 : Rational) = 0 by decide] at h
        exact h
      have squared := Bounds.Square.sq_le_sq_of_nonneg (Arithmetic.neg_le_neg_direct above) negUpper negValue
      have upperEq : (-upper) ^ 2 = upper ^ 2 := by ring1
      have valueEq : (-value) ^ 2 = value ^ 2 := by ring1
      rw [upperEq, valueEq] at squared
      exact squared
    · rw [nearest, ite_eq_right positive, ite_eq_right negative]
      have zero : (0 : Rational) ^ 2 = 0 := by decide
      rw [zero]
      exact Arithmetic.sq_nonneg_direct value

/-- The coordinatewise nearest point to the origin in the original box. -/
@[expose] def nearestPoint (box : Box) : Canonical :=
  ⟨nearest box.xLower box.xUpper, nearest box.yLower box.yUpper⟩

/-- Regard the same Gaussian coordinates as a chart point. -/
@[expose] def chartPoint (point : Canonical) : Point Rational := ⟨point.re, point.im⟩

/-- The nearest point is a member of the same original box, including collapsed intervals. -/
theorem nearestPoint_inside (box : Box) : box.Contains (nearestPoint box) :=
  ⟨(nearest_inside box.x_valid).1, (nearest_inside box.x_valid).2,
    (nearest_inside box.y_valid).1, (nearest_inside box.y_valid).2⟩

/-- Any original-box disk point forces the nearest original-box point into the disk. -/
theorem nearestPoint_disk {box : Box} {point : Canonical}
    (inside : box.Contains point) (disk : InDisk (chartPoint point)) :
    InDisk (chartPoint (nearestPoint box)) := by
  have horizontal := nearest_square_le inside.1 inside.2.1
  have vertical := nearest_square_le inside.2.2.1 inside.2.2.2
  have bound := Arithmetic.add_le_add_direct horizontal vertical
  change (nearestPoint box).re ^ 2 + (nearestPoint box).im ^ 2 ≤ point.re ^ 2 + point.im ^ 2 at bound
  unfold InDisk at disk ⊢
  rw [radiusSquared_eval] at disk ⊢
  change (nearestPoint box).re * (nearestPoint box).re +
    (nearestPoint box).im * (nearestPoint box).im ≤ 1
  change point.re * point.re + point.im * point.im ≤ 1 at disk
  rw [← pow_two, ← pow_two] at disk ⊢
  exact bound.trans disk

/-- A nonnegative negated coordinate stays nonnegative after nearest-point clipping. -/
private theorem nearest_negative_nonnegative {lower upper value : Rational}
    (below : lower ≤ value) (above : value ≤ upper) (sign : 0 ≤ -value) :
    0 ≤ -nearest lower upper := by
  have nonpositive := Arithmetic.neg_le_neg_direct sign
  rw [neg_neg, show -(0 : Rational) = 0 by decide] at nonpositive
  have clipped := nearest_nonpositive below above nonpositive
  have result := Arithmetic.neg_le_neg_direct clipped
  rw [show -(0 : Rational) = 0 by decide] at result
  exact result

/-- An original-box point in a closed quadrant puts its nearest point in that same quadrant. -/
theorem nearestPoint_quadrant {box : Box} (quarter : Quadrant) {point : Canonical}
    (inside : box.Contains point) (quadrant : Quadrant.Contains quarter (chartPoint point)) :
    Quadrant.Contains quarter (chartPoint (nearestPoint box)) := by
  revert quadrant
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun next =>
    Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) next) next) quarter
  · intro quadrant
    change 0 ≤ point.re ∧ 0 ≤ point.im at quadrant
    change 0 ≤ nearest box.xLower box.xUpper ∧ 0 ≤ nearest box.yLower box.yUpper
    exact ⟨nearest_nonnegative inside.1 inside.2.1 quadrant.1,
      nearest_nonnegative inside.2.2.1 inside.2.2.2 quadrant.2⟩
  · intro quadrant
    change 0 ≤ point.im ∧ 0 ≤ -point.re at quadrant
    change 0 ≤ nearest box.yLower box.yUpper ∧ 0 ≤ -nearest box.xLower box.xUpper
    exact ⟨nearest_nonnegative inside.2.2.1 inside.2.2.2 quadrant.1,
      nearest_negative_nonnegative inside.1 inside.2.1 quadrant.2⟩
  · intro quadrant
    change 0 ≤ -point.re ∧ 0 ≤ -point.im at quadrant
    change 0 ≤ -nearest box.xLower box.xUpper ∧ 0 ≤ -nearest box.yLower box.yUpper
    exact ⟨nearest_negative_nonnegative inside.1 inside.2.1 quadrant.1,
      nearest_negative_nonnegative inside.2.2.1 inside.2.2.2 quadrant.2⟩
  · intro quadrant
    change 0 ≤ -point.im ∧ 0 ≤ point.re at quadrant
    change 0 ≤ -nearest box.yLower box.yUpper ∧ 0 ≤ nearest box.xLower box.xUpper
    exact ⟨nearest_negative_nonnegative inside.2.2.1 inside.2.2.2 quadrant.1,
      nearest_nonnegative inside.1 inside.2.1 quadrant.2⟩

/-- An actual original-box point inside the selected closed sector. -/
@[expose] def Inside (box : Box) (quarter : Quadrant) (point : Canonical) : Prop :=
  box.Contains point ∧ Sector.Contains quarter (chartPoint point)

/-- An actual original-box point outside the selected closed sector. -/
@[expose] def Outside (box : Box) (quarter : Quadrant) (point : Canonical) : Prop :=
  box.Contains point ∧ ¬ Sector.Contains quarter (chartPoint point)

/-- Every actual inside point yields the same box's nearest inside point. -/
theorem nearestPoint_sector {box : Box} {quarter : Quadrant} {point : Canonical}
    (inside : Inside box quarter point) : Inside box quarter (nearestPoint box) :=
  ⟨nearestPoint_inside box, nearestPoint_disk inside.1 inside.2.1,
    nearestPoint_quadrant quarter inside.1 inside.2.2⟩

/-- If the four original corners lie in the disk, every point of the box lies in the disk. -/
theorem corners_disk {box : Box} {point : Canonical} (inside : box.Contains point)
    (ll : InDisk (chartPoint (Corners.lowerLeft box)))
    (lr : InDisk (chartPoint (Corners.lowerRight box)))
    (ur : InDisk (chartPoint (Corners.upperRight box)))
    (ul : InDisk (chartPoint (Corners.upperLeft box))) : InDisk (chartPoint point) := by
  unfold InDisk at ll lr ur ul ⊢
  rw [radiusSquared_eval] at ll lr ur ul ⊢
  change box.xLower * box.xLower + box.yLower * box.yLower ≤ 1 at ll
  change box.xUpper * box.xUpper + box.yLower * box.yLower ≤ 1 at lr
  change box.xUpper * box.xUpper + box.yUpper * box.yUpper ≤ 1 at ur
  change box.xLower * box.xLower + box.yUpper * box.yUpper ≤ 1 at ul
  change point.re * point.re + point.im * point.im ≤ 1
  rw [← pow_two, ← pow_two] at ll lr ur ul ⊢
  have bounds := Arithmetic.add_le_add_direct
    (Box.sq_le_endpoint_max inside.1 inside.2.1)
    (Box.sq_le_endpoint_max inside.2.2.1 inside.2.2.2)
  apply bounds.trans
  rcases Basic.le_total (box.xLower ^ 2) (box.xUpper ^ 2) with horizontal | horizontal
  · rw [Basic.max_eq_right horizontal]
    rcases Basic.le_total (box.yLower ^ 2) (box.yUpper ^ 2) with vertical | vertical
    · rw [Basic.max_eq_right vertical]; exact ur
    · rw [Basic.max_eq_left vertical]; exact lr
  · rw [Basic.max_eq_left horizontal]
    rcases Basic.le_total (box.yLower ^ 2) (box.yUpper ^ 2) with vertical | vertical
    · rw [Basic.max_eq_right vertical]; exact ul
    · rw [Basic.max_eq_left vertical]; exact ll

/-- If opposite original corners lie in one closed quadrant, the whole box does too. -/
theorem oppositeCorners_quadrant {box : Box} {point : Canonical} (quarter : Quadrant)
    (inside : box.Contains point)
    (ll : Quadrant.Contains quarter (chartPoint (Corners.lowerLeft box)))
    (ur : Quadrant.Contains quarter (chartPoint (Corners.upperRight box))) :
    Quadrant.Contains quarter (chartPoint point) := by
  revert ll ur
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun next =>
    Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) next) next) quarter
  · intro ll _
    change 0 ≤ box.xLower ∧ 0 ≤ box.yLower at ll
    change 0 ≤ point.re ∧ 0 ≤ point.im
    exact ⟨ll.1.trans inside.1, ll.2.trans inside.2.2.1⟩
  · intro ll ur
    change 0 ≤ box.yLower ∧ 0 ≤ -box.xLower at ll
    change 0 ≤ box.yUpper ∧ 0 ≤ -box.xUpper at ur
    change 0 ≤ point.im ∧ 0 ≤ -point.re
    exact ⟨ll.1.trans inside.2.2.1, ur.2.trans (Arithmetic.neg_le_neg_direct inside.2.1)⟩
  · intro _ ur
    change 0 ≤ -box.xUpper ∧ 0 ≤ -box.yUpper at ur
    change 0 ≤ -point.re ∧ 0 ≤ -point.im
    exact ⟨ur.1.trans (Arithmetic.neg_le_neg_direct inside.2.1),
      ur.2.trans (Arithmetic.neg_le_neg_direct inside.2.2.2)⟩
  · intro ll ur
    change 0 ≤ -box.yLower ∧ 0 ≤ box.xLower at ll
    change 0 ≤ -box.yUpper ∧ 0 ≤ box.xUpper at ur
    change 0 ≤ -point.im ∧ 0 ≤ point.re
    exact ⟨ur.1.trans (Arithmetic.neg_le_neg_direct inside.2.2.2), ll.2.trans inside.1⟩

/-- Four original sector corners force every point of the same box into that sector. -/
theorem corners_sector {box : Box} {quarter : Quadrant} {point : Canonical}
    (inside : box.Contains point)
    (ll : Sector.Contains quarter (chartPoint (Corners.lowerLeft box)))
    (lr : Sector.Contains quarter (chartPoint (Corners.lowerRight box)))
    (ur : Sector.Contains quarter (chartPoint (Corners.upperRight box)))
    (ul : Sector.Contains quarter (chartPoint (Corners.upperLeft box))) :
    Sector.Contains quarter (chartPoint point) :=
  ⟨corners_disk inside ll.1 lr.1 ur.1 ul.1, oppositeCorners_quadrant quarter inside ll.2 ur.2⟩

/-- Decide the original-box and sector comparisons for an inside candidate. -/
instance insideDecidable (box : Box) (quarter : Quadrant) (point : Canonical) :
    Decidable (Inside box quarter point) := inferInstanceAs (Decidable (_ ∧ _))

/-- Decide the original-box and sector comparisons for an outside candidate. -/
instance outsideDecidable (box : Box) (quarter : Quadrant) (point : Canonical) :
    Decidable (Outside box quarter point) := inferInstanceAs (Decidable (_ ∧ _))

set_option genInjectivity false in
/-- Two actual rational points in one original box with opposite sector membership. -/
structure Witness (box : Box) (quarter : Quadrant) where
  /-- The inside point. -/
  insidePoint : Canonical
  /-- The outside point. -/
  outsidePoint : Canonical
  /-- Membership in the original box and sector. -/
  inside : Inside box quarter insidePoint
  /-- Membership in the original box and failure of sector membership. -/
  outside : Outside box quarter outsidePoint

constructive_injectivity Witness

/-- Check one candidate pair by executable exact comparisons. -/
@[expose] def probe (box : Box) (quarter : Quadrant) (inside outside : Canonical) :
    Option (Witness box quarter) :=
  if h : Inside box quarter inside ∧ Outside box quarter outside then
    some ⟨inside, outside, h.1, h.2⟩
  else none

/-- Search the nearest point against the four original box corners in side order.

A returned witness carries both exact membership proofs. A failed search alone
is not yet a certificate that the original box is uniform.
-/
@[expose] def search (box : Box) (quarter : Quadrant) : Option (Witness box quarter) :=
  let inside := nearestPoint box
  match probe box quarter inside (Corners.lowerLeft box) with
  | some result => some result
  | none => match probe box quarter inside (Corners.lowerRight box) with
    | some result => some result
    | none => match probe box quarter inside (Corners.upperRight box) with
      | some result => some result
      | none => probe box quarter inside (Corners.upperLeft box)

/-- A returned witness proves the box actually meets and leaves the original sector. -/
theorem search_sound {box : Box} {quarter : Quadrant} {witness : Witness box quarter}
    (_found : search box quarter = some witness) :
    (∃ point, Inside box quarter point) ∧ ∃ point, Outside box quarter point :=
  ⟨⟨witness.insidePoint, witness.inside⟩, ⟨witness.outsidePoint, witness.outside⟩⟩

/-- An outside witness identifies an exit from the closed quadrant or from the disk. -/
theorem Witness.outside_reason {box : Box} {quarter : Quadrant} (witness : Witness box quarter) :
    ¬ Quadrant.Contains quarter (chartPoint witness.outsidePoint) ∨
      ¬ InDisk (chartPoint witness.outsidePoint) := by
  by_cases quadrant : Quadrant.Contains quarter (chartPoint witness.outsidePoint)
  · exact Or.inr (fun disk => witness.outside.2 ⟨disk, quadrant⟩)
  · exact Or.inl quadrant

/-- Check whether the returned outside point exits the original closed quadrant. -/
@[expose] def Witness.quadrantExit {box : Box} {quarter : Quadrant} (witness : Witness box quarter) : Bool :=
  decide (¬ Quadrant.Contains quarter (chartPoint witness.outsidePoint))

/-- A selected quadrant exit proves failure of the original closed quadrant. -/
theorem Witness.quadrantExit_sound {box : Box} {quarter : Quadrant} (witness : Witness box quarter)
    (exit : witness.quadrantExit = true) : ¬ Quadrant.Contains quarter (chartPoint witness.outsidePoint) :=
  of_decide_eq_true exit

/-- If the outside point does not exit the quadrant, it lies outside the disk. -/
theorem Witness.diskExit_of_not_quadrantExit {box : Box} {quarter : Quadrant} (witness : Witness box quarter)
    (exit : witness.quadrantExit = false) : ¬ InDisk (chartPoint witness.outsidePoint) := by
  have noExit : ¬ ¬ Quadrant.Contains quarter (chartPoint witness.outsidePoint) := of_decide_eq_false exit
  by_cases quadrant : Quadrant.Contains quarter (chartPoint witness.outsidePoint)
  · exact fun disk => witness.outside.2 ⟨disk, quadrant⟩
  · exact False.elim (noExit quadrant)

/-- A candidate pair with its two certificates is returned by the exact probe. -/
private theorem probe_success {box : Box} {quarter : Quadrant} {first last : Canonical}
    (inside : Inside box quarter first) (outside : Outside box quarter last) :
    ∃ witness, probe box quarter first last = some witness := by
  unfold probe
  rw [dite_eq_left ⟨inside, outside⟩]
  exact ⟨_, rfl⟩

/-- A failed probe with an inside candidate cannot have an outside second candidate. -/
private theorem sector_of_probe_none {box : Box} {quarter : Quadrant} {first last : Canonical}
    (inside : Inside box quarter first) (member : box.Contains last)
    (failed : probe box quarter first last = none) : Sector.Contains quarter (chartPoint last) := by
  by_cases sector : Sector.Contains quarter (chartPoint last)
  · exact sector
  · obtain ⟨witness, found⟩ := probe_success inside ⟨member, sector⟩
    cases failed.symm.trans found

/-- A mixed box causes the finite nearest-point and original-corner search to succeed.

Every inside point transfers to the nearest point. If all four probes failed,
the four corners would lie in the sector, forcing the supplied outside point
into the sector as well. This includes axis and circle equality and point boxes.
-/
theorem search_complete {box : Box} {quarter : Quadrant} {first last : Canonical}
    (inside : Inside box quarter first) (outside : Outside box quarter last) :
    ∃ witness, search box quarter = some witness := by
  have nearestInside := nearestPoint_sector inside
  cases ll : probe box quarter (nearestPoint box) (Corners.lowerLeft box) with
  | some witness =>
      exact ⟨witness, by unfold search; dsimp only; rw [ll]⟩
  | none =>
    cases lr : probe box quarter (nearestPoint box) (Corners.lowerRight box) with
    | some witness =>
        exact ⟨witness, by unfold search; dsimp only; rw [ll, lr]⟩
    | none =>
      cases ur : probe box quarter (nearestPoint box) (Corners.upperRight box) with
      | some witness =>
          exact ⟨witness, by unfold search; dsimp only; rw [ll, lr, ur]⟩
      | none =>
        cases ul : probe box quarter (nearestPoint box) (Corners.upperLeft box) with
        | some witness =>
            exact ⟨witness, by unfold search; dsimp only; rw [ll, lr, ur, ul]⟩
        | none =>
            have allLL := sector_of_probe_none nearestInside
              (show box.Contains (Corners.lowerLeft box) from ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩) ll
            have allLR := sector_of_probe_none nearestInside
              (show box.Contains (Corners.lowerRight box) from ⟨box.x_valid, le_rfl, le_rfl, box.y_valid⟩) lr
            have allUR := sector_of_probe_none nearestInside
              (show box.Contains (Corners.upperRight box) from ⟨box.x_valid, le_rfl, box.y_valid, le_rfl⟩) ur
            have allUL := sector_of_probe_none nearestInside
              (show box.Contains (Corners.upperLeft box) from ⟨le_rfl, box.x_valid, box.y_valid, le_rfl⟩) ul
            exact False.elim (outside.2 (corners_sector outside.1 allLL allLR allUR allUL))

/-- Select a mixed original box for a fixed actual quarter. -/
@[expose] def selected (quarter : Quadrant) (box : Box) : Bool :=
  (search box quarter).isSome

/-- The executable original-box selector is sound and complete for mixed sector membership. -/
theorem selected_iff (quarter : Quadrant) (box : Box) :
    selected quarter box = true ↔
      (∃ point, Inside box quarter point) ∧ ∃ point, Outside box quarter point := by
  constructor
  · intro chosen
    cases found : search box quarter with
    | none =>
        change (search box quarter).isSome = true at chosen
        rw [found] at chosen
        cases chosen
    | some witness => exact search_sound found
  · rintro ⟨⟨first, inside⟩, ⟨last, outside⟩⟩
    obtain ⟨witness, found⟩ := search_complete inside outside
    change (search box quarter).isSome = true
    rw [found]
    rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.MixedMask
