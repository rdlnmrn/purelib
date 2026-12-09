module
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Density

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Coherence

meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Arbitrary tags on the original physical sector grid

Tags remain attached to the original closed squares and are evaluated after the
same quadrant rotation as the retained reading. The resulting sum uses the
original ordered grid and square area.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational.Geometric
open Purelib.Algebra
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

set_option genInjectivity false in
/-- A rational tag in each original closed square of a retained reading. -/
structure Tagged (quarter : Quadrant) (depth : Nat) where
  /-- The original reading, including its circle cache. -/
  reading : Reading quarter depth
  /-- The independently chosen point in each original square. -/
  tag : Grid.Index (2 ^ depth) → Point Rational
  /-- Every tag belongs to the square carrying its original index. -/
  inside : ∀ index, Grid.Contains index (tag index)

constructive_injectivity Tagged

/-- The rotated point for an original square's independently chosen tag. -/
@[expose] def Tagged.point {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (index : Grid.Index (2 ^ depth)) : Point Rational :=
  Quadrant.rotate quarter (tagged.tag index)

/-- Evaluate the signed density when the rotated tag lies in the actual sector. -/
@[expose] def Tagged.contribution {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (index : Grid.Index (2 ^ depth)) : Rational :=
  if decide (Contains quarter (tagged.point index)) then
    -density.eval (Point.environment (tagged.point index)) else 0

/-- The tagged contribution satisfies the global signed-density range. -/
theorem Tagged.contribution_range {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    (index : Grid.Index (2 ^ depth)) : -4 ≤ tagged.contribution index ∧ tagged.contribution index ≤ 0 := by
  unfold Tagged.contribution
  split
  · exact negative_density_magnitude (tagged.point index)
  · exact ⟨by decide, le_rfl⟩

/-- Sum tagged contributions in original grid order using the original area. -/
@[expose] def Tagged.value {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth) : Rational :=
  coordinateSum (tagged.reading.grid.cells.map (fun index => tagged.contribution index)) *
    Grid.area (2 ^ depth)

/-- The rotated tag lies in the original rotated square. -/
theorem Tagged.cell_contains {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    (index : Grid.Index (2 ^ depth)) :
    Grid.QuadrantContains quarter index (tagged.point index) := by
  change Grid.Contains index (Quadrant.unrotate quarter (Quadrant.rotate quarter (tagged.tag index)))
  rewrite [Quadrant.unrotate_rotate]
  exact tagged.inside index

/-- Opposite decisions of an original corner and its tag belong to the retained circle cache. -/
theorem Tagged.disagreement_circle {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    (index : Grid.Index (2 ^ depth))
    (originalInside : (Cell.build quarter index).included = true)
    (tagOutside : decide (Contains quarter (tagged.point index)) = false) :
    index ∈ tagged.reading.grid.circleCells := by
  apply circle_of_sector_disagreement tagged.reading.grid quarter index
    (sample quarter index) (tagged.point index)
    (sample_contains tagged.reading.grid.positive quarter index) (tagged.cell_contains index)
    ((Cell.build quarter index).sector_of_included originalInside)
  intro sector
  have included : decide (Contains quarter (tagged.point index)) = true := by
    exact decide_eq_true sector
  cases tagOutside.symm.trans included

/-- The reverse disagreement also belongs to the retained circle cache. -/
theorem Tagged.disagreement_circle_reverse {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    (index : Grid.Index (2 ^ depth))
    (originalOutside : (Cell.build quarter index).included = false)
    (tagInside : decide (Contains quarter (tagged.point index)) = true) : index ∈ tagged.reading.grid.circleCells := by
  have outside (cell : Cell quarter (2 ^ depth)) (same : cell.index = index)
      (excluded : cell.included = false) : ¬ Contains quarter (sample quarter index) := by
    intro sector
    have point := cell.point_eq.trans (congrArg (sample quarter) same)
    have included : decide (Contains quarter cell.point) = true := decide_eq_true (point.symm ▸ sector)
    cases excluded.symm.trans (cell.included_eq.trans included)
  exact circle_of_sector_disagreement tagged.reading.grid quarter index
    (tagged.point index) (sample quarter index)
    (tagged.cell_contains index) (sample_contains tagged.reading.grid.positive quarter index)
    (of_decide_eq_true tagInside) (outside (Cell.build quarter index) rfl originalOutside)

/-- Away from the circle cache, original and tagged contributions have the same-square oscillation bound. -/
theorem Tagged.contribution_square {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    (index : Grid.Index (2 ^ depth)) (outside : index ∉ tagged.reading.grid.circleCells) :
    ((Cell.build quarter index).contribution - tagged.contribution index) ^ 2 ≤
      1351680 * (2 * (1 / ((2 ^ depth : Nat) : Rational)) ^ 2) := by
  cases original : (Cell.build quarter index).included with
  | false =>
      cases selected : decide (Contains quarter (tagged.point index)) with
      | false =>
          unfold Cell.contribution Tagged.contribution
          rewrite [original, selected]
          have mesh : (0 : Rational) ≤ (1 / ((2 ^ depth : Nat) : Rational)) ^ 2 := Arithmetic.sq_nonneg_direct _
          have coefficient : (0 : Rational) ≤ 1351680 := by
            rewrite [← densitySlope_value]
            exact densitySlope_nonnegative
          have bound := Arithmetic.mul_nonneg_direct coefficient
            (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) mesh)
          have zero : ((0 : Rational) - 0) ^ 2 = 0 := by ring1
          change ((0 : Rational) - 0) ^ 2 ≤ _
          rewrite [zero]
          exact bound
      | true => exact False.elim (outside (tagged.disagreement_circle_reverse index original selected))
  | true =>
      cases selected : decide (Contains quarter (tagged.point index)) with
      | false => exact False.elim (outside (tagged.disagreement_circle index original selected))
      | true =>
          unfold Cell.contribution Tagged.contribution
          rewrite [original, selected]
          let first : Canonical := ⟨(corner index).x, (corner index).y⟩
          let last : Canonical := ⟨(tagged.tag index).x, (tagged.tag index).y⟩
          exact signed_density_square tagged.reading.grid.positive quarter index first last
            (corner_contains tagged.reading.grid.positive index) (tagged.inside index)

/-- Each tagged difference is paid by the retained original square payment. -/
theorem Tagged.contribution_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    (index : Grid.Index (2 ^ depth)) :
    -tagged.reading.childPayment index ≤
        (Cell.build quarter index).contribution - tagged.contribution index ∧
      (Cell.build quarter index).contribution - tagged.contribution index ≤
        tagged.reading.childPayment index := by
  let _ : Decidable (index ∈ tagged.reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq index tagged.reading.grid.circleCells
  by_cases circle : index ∈ tagged.reading.grid.circleCells
  · unfold Reading.childPayment
    rewrite [ite_eq_left circle]
    have first := (Cell.build quarter index).contribution_range
    have last := tagged.contribution_range index
    have lower := Arithmetic.sub_le_sub_direct first.1 last.2
    have upper := Arithmetic.sub_le_sub_direct first.2 last.1
    constructor
    · have equal : (-4 : Rational) = -4 - 0 := by ring1
      exact equal.trans_le lower
    · have equal : (0 : Rational) - (-4) = 4 := by ring1
      exact upper.trans_eq equal
  · unfold Reading.childPayment
    rewrite [ite_eq_right circle]
    have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
      (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct tagged.reading.grid.positive)).le
    have coefficient : (0 : Rational) ≤ 2000 := by
      rewrite [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
      decide
    have constants : (1351680 : Rational) * 2 ≤ 2000 ^ 2 := by
      rewrite [show (1351680 : Rational) = Fraction.Cast.fromInt 1351680 from
        Fraction.Cast.natCast_eq_fromInt 1351680,
        show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
      decide
    have squares := Arithmetic.mul_le_mul_of_nonneg_right_direct constants
      (Arithmetic.sq_nonneg_direct (1 / ((2 ^ depth : Nat) : Rational)))
    have lower : (1351680 : Rational) * (2 * (1 / ((2 ^ depth : Nat) : Rational)) ^ 2) =
        (1351680 * 2) * (1 / ((2 ^ depth : Nat) : Rational)) ^ 2 := by ring1
    have upper : (2000 : Rational) ^ 2 * (1 / ((2 ^ depth : Nat) : Rational)) ^ 2 =
        (2000 * (1 / ((2 ^ depth : Nat) : Rational))) ^ 2 := by ring1
    have paid := (tagged.contribution_square index circle).trans
      (lower.le.trans (squares.trans_eq upper))
    have radius := Arithmetic.mul_nonneg_direct coefficient mesh
    exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct radius paid, Arithmetic.le_of_sq_le_sq_direct radius paid⟩

/-- The original reading and tagged sum differ by the summed retained square payments. -/
theorem Tagged.value_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth) :
    -(coordinateSum ((Grid.squares (2 ^ depth)).map tagged.reading.childPayment) * Grid.area (2 ^ depth)) ≤
        tagged.reading.value - tagged.value ∧
      tagged.reading.value - tagged.value ≤
        coordinateSum ((Grid.squares (2 ^ depth)).map tagged.reading.childPayment) * Grid.area (2 ^ depth) := by
  let delta := fun index : Grid.Index (2 ^ depth) =>
    (Cell.build quarter index).contribution - tagged.contribution index
  let payment := tagged.reading.childPayment
  have bounds (indices : List (Grid.Index (2 ^ depth))) :
      -coordinateSum (indices.map payment) ≤ coordinateSum (indices.map delta) ∧
        coordinateSum (indices.map delta) ≤ coordinateSum (indices.map payment) := by
    induction indices with
    | nil =>
        change -(0 : Rational) ≤ 0 ∧ 0 ≤ 0
        have zero : -(0 : Rational) = 0 := by ring1
        rewrite [zero]
        exact ⟨le_rfl, le_rfl⟩
    | cons index indices ih =>
        change -(payment index + coordinateSum (indices.map payment)) ≤
            delta index + coordinateSum (indices.map delta) ∧
          delta index + coordinateSum (indices.map delta) ≤ payment index + coordinateSum (indices.map payment)
        constructor
        · have equal : -(payment index + coordinateSum (indices.map payment)) =
              -payment index + -coordinateSum (indices.map payment) := by ring1
          exact equal.trans_le (Arithmetic.add_le_add_direct (tagged.contribution_paid index).1 ih.1)
        · exact Arithmetic.add_le_add_direct (tagged.contribution_paid index).2 ih.2
  have sum_difference (indices : List (Grid.Index (2 ^ depth))) :
      coordinateSum (indices.map delta) =
        coordinateSum (indices.map (fun index => (Cell.build quarter index).contribution)) -
          coordinateSum (indices.map tagged.contribution) := by
    induction indices with
    | nil => change (0 : Rational) = 0 - 0; ring1
    | cons index indices ih =>
        change delta index + coordinateSum (indices.map delta) =
          ((Cell.build quarter index).contribution + coordinateSum
            (indices.map (fun index => (Cell.build quarter index).contribution))) -
          (tagged.contribution index + coordinateSum (indices.map tagged.contribution))
        rewrite [ih]
        dsimp only [delta]
        ring1
  have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct tagged.reading.grid.positive)).le
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := Arithmetic.mul_nonneg_direct mesh mesh
  have bound := bounds (Grid.squares (2 ^ depth))
  have lower := Arithmetic.mul_le_mul_of_nonneg_right_direct bound.1 area
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct bound.2 area
  rewrite [sum_difference] at lower upper
  have negative : -coordinateSum ((Grid.squares (2 ^ depth)).map payment) * Grid.area (2 ^ depth) =
      -(coordinateSum ((Grid.squares (2 ^ depth)).map payment) * Grid.area (2 ^ depth)) := by ring1
  have difference : (coordinateSum ((Grid.squares (2 ^ depth)).map
        (fun index => (Cell.build quarter index).contribution)) -
      coordinateSum ((Grid.squares (2 ^ depth)).map tagged.contribution)) * Grid.area (2 ^ depth) =
      tagged.reading.value - tagged.value := by
    rewrite [tagged.reading.value_eq_indexed_sum]
    unfold Tagged.value
    rewrite [tagged.reading.grid.cells_eq]
    ring1
  rewrite [negative, difference] at lower
  rewrite [difference] at upper
  exact ⟨lower, upper⟩

/-- The actual tagged sum has the original mesh and retained circle-area bound. -/
theorem Tagged.value_area_bound {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth) :
    -(2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) ≤
        tagged.reading.value - tagged.value ∧
      tagged.reading.value - tagged.value ≤
        2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea := by
  have bound := tagged.value_paid
  have payment := tagged.reading.childPayment_area_le
  exact ⟨(Arithmetic.neg_le_neg_direct payment).trans bound.1, bound.2.trans payment⟩

/-- The tagged comparison has an explicit reciprocal-mesh payment. -/
theorem Tagged.value_bound {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth) :
    -(2016 / ((2 ^ depth : Nat) : Rational)) ≤ tagged.reading.value - tagged.value ∧
      tagged.reading.value - tagged.value ≤ 2016 / ((2 ^ depth : Nat) : Rational) := by
  have circle := Arithmetic.mul_le_mul_of_nonneg_left_direct tagged.reading.boundary_payments.1
    (show (0 : Rational) ≤ 4 by decide)
  have sum := Arithmetic.add_le_add_direct
    (show 2000 * (1 / ((2 ^ depth : Nat) : Rational)) ≤
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) from le_rfl) circle
  have equal : 2000 * (1 / ((2 ^ depth : Nat) : Rational)) +
      4 * (4 / ((2 ^ depth : Nat) : Rational)) = 2016 / ((2 ^ depth : Nat) : Rational) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have paid := sum.trans_eq equal
  have bound := tagged.value_area_bound
  exact ⟨(Arithmetic.neg_le_neg_direct paid).trans bound.1, bound.2.trans paid⟩

/-- Any retained reading has the same indexed value as the canonical reading at that depth. -/
theorem Reading.value_eq_build {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.value = (Reading.build quarter depth).value := by
  rewrite [reading.value_eq_indexed_sum, (Reading.build quarter depth).value_eq_indexed_sum]
  rfl

/-- The coherent later-reading allowance is the square of its explicit mesh payment. -/
private theorem later_payment_square (depth : Nat) :
    (4032 / ((2 ^ depth : Nat) : Rational)) ^ 2 = quarterRadius (4 * adjacentScale) depth := by
  rewrite [adjacentScale_eq]
  have castPower : ((2 ^ depth : Nat) : Rational) = (2 : Rational) ^ depth := NatCast.pow 2 depth
  have half : (1 / 2 : Rational) = (2 : Rational)⁻¹ := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
    rfl
  have power : ((1 / 2 : Rational) ^ depth) ^ 2 = (1 / 4 : Rational) ^ depth := by
    rewrite [← pow_mul, Nat.mul_comm depth 2, pow_mul]
    rfl
  rewrite [castPower, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct,
    ← half, quarterRadius_eq_mul_pow]
  calc
    _ = (4 * 4064256) * ((1 / 2 : Rational) ^ depth) ^ 2 := by ring1
    _ = _ := by rewrite [power]; rfl

/-- Every later original reading is paid from the same earlier retained reading. -/
theorem Reading.later_bound {quarter : Quadrant} {depth later : Nat} (reading : Reading quarter depth)
    (last : Reading quarter later) (ordered : depth ≤ later) :
    -(4032 / ((2 ^ depth : Nat) : Rational)) ≤ reading.value - last.value ∧
      reading.value - last.value ≤ 4032 / ((2 ^ depth : Nat) : Rational) := by
  have square := approximation_later quarter ordered
  change ((Reading.build quarter later).value - (Reading.build quarter depth).value) ^ 2 +
    (0 - 0 : Rational) ^ 2 ≤ _ at square
  have equal : ((Reading.build quarter later).value - (Reading.build quarter depth).value) ^ 2 +
      (0 - 0 : Rational) ^ 2 = (reading.value - last.value) ^ 2 := by
    rewrite [reading.value_eq_build, last.value_eq_build]
    ring1
  rewrite [equal, ← later_payment_square] at square
  have positive : (0 : Rational) ≤ 4032 / ((2 ^ depth : Nat) : Rational) := by
    apply Field.div_nonneg_direct
    · rewrite [show (4032 : Rational) = Fraction.Cast.fromInt 4032 from Fraction.Cast.natCast_eq_fromInt 4032]
      decide
    · exact (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive).le
  exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct positive square, Arithmetic.le_of_sq_le_sq_direct positive square⟩

/-- Independently chosen later tags compare with the same retained earlier reading. -/
theorem Tagged.later_bound {quarter : Quadrant} {depth later : Nat} (reading : Reading quarter depth)
    (tagged : Tagged quarter later) (ordered : depth ≤ later) :
    -(2016 / ((2 ^ later : Nat) : Rational) + 4032 / ((2 ^ depth : Nat) : Rational)) ≤
        reading.value - tagged.value ∧
      reading.value - tagged.value ≤
        2016 / ((2 ^ later : Nat) : Rational) + 4032 / ((2 ^ depth : Nat) : Rational) := by
  have first := reading.later_bound tagged.reading ordered
  have second := tagged.value_bound
  have lower := Arithmetic.add_le_add_direct first.1 second.1
  have upper := Arithmetic.add_le_add_direct first.2 second.2
  have sum : reading.value - tagged.reading.value + (tagged.reading.value - tagged.value) =
      reading.value - tagged.value := by ring1
  have negative : -(4032 / ((2 ^ depth : Nat) : Rational)) +
      -(2016 / ((2 ^ later : Nat) : Rational)) =
      -(2016 / ((2 ^ later : Nat) : Rational) + 4032 / ((2 ^ depth : Nat) : Rational)) := by ring1
  have positive : 4032 / ((2 ^ depth : Nat) : Rational) + 2016 / ((2 ^ later : Nat) : Rational) =
      2016 / ((2 ^ later : Nat) : Rational) + 4032 / ((2 ^ depth : Nat) : Rational) := by ring1
  rewrite [negative, sum] at lower
  rewrite [sum, positive] at upper
  exact ⟨lower, upper⟩

/-- Select an original reading whose mesh pays a positive tagged-comparison request.

The retained observation supplies the original earlier reading and its caches.
Later tags remain independently chosen in their own original squares.
-/
@[expose] def taggedObservation (quarter : Quadrant) (request : Rational) (positive : 0 < request) :
    Observation quarter (request / 3) :=
  Observation.build quarter (request / 3) (Field.div_pos_direct positive (by decide))

/-- The selected original reading pays the request for every later independently tagged grid. -/
theorem taggedObservation_later {quarter : Quadrant} {request : Rational} (positive : 0 < request)
    {later : Nat} (tagged : Tagged quarter later)
    (ordered : (taggedObservation quarter request positive).depth ≤ later) :
    -request ≤ (taggedObservation quarter request positive).first.value - tagged.value ∧
      (taggedObservation quarter request positive).first.value - tagged.value ≤ request := by
  generalize taggedObservation quarter request positive = observation at ordered ⊢
  have depthPositive : (0 : Rational) < ((2 ^ observation.depth : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide))
  have powerOrder : ((2 ^ observation.depth : Nat) : Rational) ≤ ((2 ^ later : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.pow_le_pow_right (by decide) ordered)
  have coefficient : (0 : Rational) ≤ 2016 := by
    rewrite [show (2016 : Rational) = Fraction.Cast.fromInt 2016 from Fraction.Cast.natCast_eq_fromInt 2016]
    decide
  have monotone : 2016 / ((2 ^ later : Nat) : Rational) ≤
      2016 / ((2 ^ observation.depth : Nat) : Rational) :=
    Field.div_le_div_of_nonneg_left_direct coefficient depthPositive powerOrder
  have firstPayment : 2016 / ((2 ^ observation.depth : Nat) : Rational) ≤ request / 3 := by
    have paid := observation.payment_le
    rewrite [observation.payment_eq] at paid
    exact paid
  have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct firstPayment (show (0 : Rational) ≤ 2 by decide)
  have twice : 2 * (2016 / ((2 ^ observation.depth : Nat) : Rational)) =
      4032 / ((2 ^ observation.depth : Nat) : Rational) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [twice] at doubled
  have paid := Arithmetic.add_le_add_direct (monotone.trans firstPayment) doubled
  have equal : request / 3 + 2 * (request / 3) = request := by
    have third : (3 : Rational)⁻¹ * 3 = 1 := by decide
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = request * ((3 : Rational)⁻¹ * 3) := by ring1
      _ = request := by rewrite [third]; ring1
  have bound := Tagged.later_bound observation.first tagged ordered
  have total := paid.trans_eq equal
  exact ⟨(Arithmetic.neg_le_neg_direct total).trans bound.1, bound.2.trans total⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
