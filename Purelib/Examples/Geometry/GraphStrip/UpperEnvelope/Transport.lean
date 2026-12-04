module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Incidence
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Whole-region transport for the isolated upper-envelope boundary -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

/-- The whole region uses the exact maximum of the two original upper graph heights. -/
@[expose] public def height (x : Rational) : Rational := UpperCrossing.upper horizontal parabola x

/-- The original horizontal graph bounds every fibre height below by one half. -/
public theorem height_lower (x : Rational) : (1 / 2 : Rational) ≤ height x := by
  change (1 / 2 : Rational) ≤ max (ordinate horizontal x) (ordinate parabola x)
  rw [horizontal_ordinate]
  exact Basic.le_max_left _ _

/-- The actual fibre heights stay within the original unit square. -/
public theorem height_upper {x : Rational} (inside : extent.Contains x) : height x ≤ 1 := by
  change max (ordinate horizontal x) (ordinate parabola x) ≤ 1
  rw [horizontal_ordinate, parabola_ordinate]
  exact Basic.max_le (by decide +kernel)
    ((Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel))

/-- Increase of the original envelope is bounded by the same parabolic modulus. -/
private theorem height_forward {x y : Rational} (first : extent.Contains x) (last : extent.Contains y)
    (ordered : x ≤ y) : height x ≤ height y ∧ height y - height x ≤ 2 * (y - x) := by
  have raw := parabola_mono x y first last ordered
  have firstEq := horizontal_ordinate x
  have lastEq := horizontal_ordinate y
  have firstToLast : ordinate horizontal x ≤ ordinate horizontal y := (firstEq.trans lastEq.symm).le
  have lastToFirst : ordinate horizontal y ≤ ordinate horizontal x := (lastEq.trans firstEq.symm).le
  have horizontalFirst : ordinate horizontal x ≤ height x := Basic.le_max_left _ _
  have horizontalLast : ordinate horizontal y ≤ height y := Basic.le_max_left _ _
  have verticalFirst : ordinate parabola x ≤ height x := Basic.le_max_right _ _
  have verticalLast : ordinate parabola y ≤ height y := Basic.le_max_right _ _
  have slope : 0 ≤ (2 : Rational) * (y - x) :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sub_nonneg_direct ordered)
  constructor
  · exact Basic.max_le (firstToLast.trans horizontalLast) (raw.trans verticalLast)
  · have raised : ordinate horizontal y ≤ height x + (2 : Rational) * (y - x) :=
      (lastToFirst.trans horizontalFirst).trans
        ((show height x = height x + 0 by ring1).trans_le
          (Arithmetic.add_le_add_direct (Basic.le_refl _) slope))
    have verticalRaised : ordinate parabola y ≤ height x + (2 : Rational) * (y - x) := by
      have variation := parabola_variation x y first last ordered
      have paid := Arithmetic.add_le_add_direct verticalFirst variation
      exact (show ordinate parabola y = ordinate parabola x + (ordinate parabola y - ordinate parabola x) by
        ring1).trans_le paid
    have envelope : height y ≤ height x + 2 * (y - x) := Basic.max_le raised verticalRaised
    exact (Arithmetic.sub_le_sub_right_direct envelope (height x)).trans_eq (by ring1)

/-- The original envelope has a finite Lipschitz bound across the isolated branch switch. -/
public theorem height_variation {x y : Rational} (first : extent.Contains x) (last : extent.Contains y) :
    Fraction.abs (height x - height y) ≤ 2 * Fraction.abs (x - y) := by
  rcases Basic.le_total x y with before | after
  · rw [abs_sub_comm_direct (height x) (height y), abs_sub_comm_direct x y,
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct (height_forward first last before).1),
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct before)]
    exact (height_forward first last before).2
  · rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct (height_forward last first after).1),
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct after)]
    exact (height_forward last first after).2

/-- Transport the complete unit square to the original region by the original positive fibre height. -/
@[expose] public def lift (point : Canonical) : Canonical :=
  ⟨point.re, point.im * height point.re⟩

/-- Invert the same original positive vertical scaling at each original horizontal coordinate. -/
@[expose] public def lower (point : Canonical) : Canonical :=
  ⟨point.re, point.im / height point.re⟩

/-- Every unit-square point is sent into the exact original physical region. -/
public theorem lift_inside {point : Canonical} (inside : Box.unit.Contains point) : Contains (lift point) := by
  let h := height point.re
  have positive : 0 < h := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le (height_lower point.re)
  have ceiling := height_upper (x := point.re) ⟨inside.1, inside.2.1⟩
  have upper : point.im * h ≤ h :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2.2.2 positive.le).trans_eq (Fraction.Field.one_mul _)
  exact ⟨⟨inside.1, inside.2.1, Arithmetic.mul_nonneg_direct inside.2.2.1 positive.le, upper.trans ceiling⟩, upper⟩

/-- Every original physical point returns to the original unit-square domain. -/
public theorem lower_inside {point : Canonical} (inside : Contains point) : Box.unit.Contains (lower point) := by
  let h := height point.re
  have positive : 0 < h := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le (height_lower point.re)
  have width : point.im / h ≤ 1 :=
    (Field.div_le_iff_pos positive).mpr (inside.2.trans_eq (Fraction.Field.one_mul _).symm)
  exact ⟨inside.1.1, inside.1.2.1, Field.div_nonneg_direct inside.1.2.2.1 positive.le, width⟩

/-- The complete forward and inverse region transports preserve each original point in both orders. -/
public theorem roundtrip (point : Canonical) :
    lower (lift point) = point ∧ lift (lower point) = point := by
  let h := height point.re
  have positive : 0 < h := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le (height_lower point.re)
  constructor
  · apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · change (point.im * h) / h = point.im
      rw [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = point.im * (h * h⁻¹) := by ring1
        _ = _ := by rw [Fraction.Field.mul_inv_cancel _ positive.ne', Fraction.Field.mul_one_direct]
  · exact Purelib.Data.Gaussian.Basic.ext rfl (Fraction.Field.div_mul_cancel_of_ne point.im h positive.ne')

/-- The whole forward transport preserves the horizontal coordinate and has a finite vertical displacement bound. -/
public theorem lift_variation {first last : Canonical} (before : Box.unit.Contains first)
    (after : Box.unit.Contains last) :
    Fraction.abs ((lift first).im - (lift last).im) ≤
      Fraction.abs (first.im - last.im) + 2 * Fraction.abs (first.re - last.re) := by
  let h := height first.re
  let k := height last.re
  have firstInside : extent.Contains first.re := ⟨before.1, before.2.1⟩
  have lastInside : extent.Contains last.re := ⟨after.1, after.2.1⟩
  have hNonnegative : 0 ≤ h := (by decide +kernel : (0 : Rational) ≤ 1 / 2).trans (height_lower first.re)
  have hBound := height_upper firstInside
  have variation := height_variation firstInside lastInside
  change Fraction.abs (first.im * h - last.im * k) ≤ _
  rw [show first.im * h - last.im * k =
    (first.im - last.im) * h + last.im * (h - k) by ring1]
  have firstTerm : Fraction.abs ((first.im - last.im) * h) ≤ Fraction.abs (first.im - last.im) := by
    rw [abs_mul_direct, abs_of_nonnegative hNonnegative]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct hBound (Arithmetic.abs_nonneg_direct _)).trans_eq
      (Fraction.Field.mul_one_direct _)
  have lastTerm : Fraction.abs (last.im * (h - k)) ≤ 2 * Fraction.abs (first.re - last.re) := by
    rw [abs_mul_direct, abs_of_nonnegative after.2.2.1]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct after.2.2.2 (Arithmetic.abs_nonneg_direct _)).trans_eq
      (Fraction.Field.one_mul _) |>.trans variation
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstTerm lastTerm)

/-- Reciprocal heights remain uniformly bounded and obey the original reciprocal difference law. -/
private theorem inverse_height_variation {x y : Rational} (first : extent.Contains x) (last : extent.Contains y) :
    Fraction.abs ((height x)⁻¹ - (height y)⁻¹) ≤ 8 * Fraction.abs (x - y) := by
  let h := height x
  let k := height y
  have halfPositive : (0 : Rational) < 1 / 2 := by decide +kernel
  have hPositive := halfPositive.trans_le (height_lower x)
  have kPositive := halfPositive.trans_le (height_lower y)
  have productPositive := Arithmetic.mul_pos_direct hPositive kPositive
  have productLower : (1 / 4 : Rational) ≤ h * k :=
    (show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct (height_lower x) (height_lower y) halfPositive.le hPositive.le)
  have inverseUpper : (h * k)⁻¹ ≤ 4 :=
    (Field.inv_le_inv_of_pos_direct (by decide +kernel) productLower).trans_eq (by decide +kernel)
  have diff : h⁻¹ - k⁻¹ = (k - h) / (h * k) := by
    have firstInv : (1 : Rational) / h = h⁻¹ := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
    have lastInv : (1 : Rational) / k = k⁻¹ := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
    rw [← firstInv, ← lastInv, Fraction.Field.div_sub_div_direct _ _ _ _ hPositive.ne' kPositive.ne']
    apply congrArg (fun v : Rational => v / (h * k))
    ring1
  change Fraction.abs (h⁻¹ - k⁻¹) ≤ _
  rw [diff, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct productPositive).le, abs_sub_comm_direct k h]
  exact (Arithmetic.mul_le_mul_direct (height_variation first last) inverseUpper
    (Field.inv_pos_direct productPositive).le
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.abs_nonneg_direct _))).trans_eq (by ring1)

/-- The exact inverse whole-region transport has its own finite vertical displacement bound. -/
public theorem lower_variation {first last : Canonical} (initial : Contains first) (terminal : Contains last) :
    Fraction.abs ((lower first).im - (lower last).im) ≤
      2 * Fraction.abs (first.im - last.im) + 8 * Fraction.abs (first.re - last.re) := by
  let h := height first.re
  let k := height last.re
  have firstInside : extent.Contains first.re := ⟨initial.1.1, initial.1.2.1⟩
  have lastInside : extent.Contains last.re := ⟨terminal.1.1, terminal.1.2.1⟩
  have halfPositive : (0 : Rational) < 1 / 2 := by decide +kernel
  have invPositive := Field.inv_pos_direct (halfPositive.trans_le (height_lower first.re))
  have invUpper : h⁻¹ ≤ 2 :=
    (Field.inv_le_inv_of_pos_direct halfPositive (height_lower first.re)).trans_eq (by decide +kernel)
  change Fraction.abs (first.im / h - last.im / k) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    show first.im * h⁻¹ - last.im * k⁻¹ =
      (first.im - last.im) * h⁻¹ + last.im * (h⁻¹ - k⁻¹) by ring1]
  have firstTerm : Fraction.abs ((first.im - last.im) * h⁻¹) ≤ 2 * Fraction.abs (first.im - last.im) := by
    rw [abs_mul_direct, abs_of_nonnegative invPositive.le]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct invUpper (Arithmetic.abs_nonneg_direct _)).trans_eq
      (by ring1)
  have lastTerm : Fraction.abs (last.im * (h⁻¹ - k⁻¹)) ≤ 8 * Fraction.abs (first.re - last.re) := by
    rw [abs_mul_direct, abs_of_nonnegative terminal.1.2.2.1]
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct terminal.1.2.2.2
      (Arithmetic.abs_nonneg_direct (h⁻¹ - k⁻¹))
    exact (scaled.trans_eq (Fraction.Field.one_mul _)).trans (inverse_height_variation firstInside lastInside)
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstTerm lastTerm)

/-- The whole-region lift equals a regular original graph chart wherever the two ordinates agree. -/
private theorem chart_read {strip : GraphStrip} (regular : strip.Regular) (x y : Rational)
    (inside : strip.horizontal.Contains x) (bottom : strip.lowerAt x = 0) (top : strip.upperAt x = height x) :
    let original := strip.forward.eval ⟨x, y⟩
    (⟨original.x, original.y⟩ : Canonical) = lift ⟨x, y⟩ := by
  have actual :
      strip.forward.eval ⟨x, y⟩ = ⟨x, strip.lowerAt x + y * (strip.upperAt x - strip.lowerAt x)⟩ :=
    GraphStrip.forward_eval regular ⟨x, y⟩ inside
  rw [bottom, top] at actual
  exact Purelib.Data.Gaussian.Basic.ext (congrArg Point.x actual)
    ((congrArg Point.y actual).trans (by
      change 0 + y * (height x - 0) = y * height x
      ring1))

/-- On the left safe side the whole-region lift uses exactly the selected original horizontal graph chart. -/
public theorem left_chart_read (depth : Nat) (x y : Rational) (inside : extent.Contains x)
    (before : x < (crossing.bracket depth).interval.lower) :
    let original := (firstCell depth).forward.eval ⟨x, y⟩
    (⟨original.x, original.y⟩ : Canonical) = lift ⟨x, y⟩ := by
  have original := firstCell_geometry depth x
  have inCell := original.1.mpr ⟨inside.1, before.le.trans (cut_inside depth).1⟩
  have top : ordinate horizontal x = height x :=
    (Basic.max_eq_left (crossing.first_above depth inside before).le).symm
  exact chart_read (cells_regular depth).1 x y inCell original.2.1 (original.2.2.trans top)

/-- On the right safe side the whole-region lift uses exactly the selected original parabolic graph chart. -/
public theorem right_chart_read (depth : Nat) (x y : Rational) (inside : extent.Contains x)
    (after : (crossing.bracket depth).interval.upper < x) :
    let original := (lastCell depth).forward.eval ⟨x, y⟩
    (⟨original.x, original.y⟩ : Canonical) = lift ⟨x, y⟩ := by
  have original := lastCell_geometry depth x
  have inCell := original.1.mpr ⟨(cut_inside depth).2.trans after.le, inside.2⟩
  have top : ordinate parabola x = height x :=
    (Basic.max_eq_right (crossing.second_above depth inside after).le).symm
  exact chart_read (cells_regular depth).2 x y inCell original.2.1 (original.2.2.trans top)

/-- The upper unit marker lifts to any point at the retained fibre height. -/
private theorem lift_top {point : Canonical} (top : point.im = height point.re) :
    lift ⟨point.re, 1⟩ = point :=
  Purelib.Data.Gaussian.Basic.ext rfl ((Fraction.Field.one_mul (height point.re)).trans top.symm)

/-- The complete transport sends the corresponding top-wall points onto the two actual exterior arc fragments. -/
public theorem lift_top_arcs (depth : Nat) {time : Rational} (clock : extent.Contains time) :
    let first := arcPoint depth 2 time
    let last := arcPoint depth 3 time
    lift ⟨first.re, 1⟩ = first ∧ lift ⟨last.re, 1⟩ = last := by
  let first : Canonical := arcPoint depth 2 time
  let last : Canonical := arcPoint depth 3 time
  have actual : first.im = height first.re ∧ last.im = height last.re :=
    top_arcs_original depth clock
  change lift ⟨first.re, 1⟩ = first ∧ lift ⟨last.re, 1⟩ = last
  exact ⟨lift_top (point := first) actual.1, lift_top (point := last) actual.2⟩

/-- The transported original top-wall marker lies in the exact physical uncertainty box at every stage. -/
public theorem lift_crossing_marker (depth : Nat) :
    (enclosure depth).Contains (lift ⟨cut depth, 1⟩) := by
  have actual := arcs_enclosed depth (cut_inside depth)
  change (enclosure depth).Contains ⟨cut depth, 1 * height (cut depth)⟩
  rw [Fraction.Field.one_mul]
  change (enclosure depth).Contains ⟨cut depth, max (ordinate horizontal (cut depth)) (ordinate parabola (cut depth))⟩
  exact ⟨actual.1.1, actual.1.2.1,
    actual.1.2.2.1.trans (Basic.le_max_left _ _), Basic.max_le actual.1.2.2.2 actual.2.2.2.2⟩

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
