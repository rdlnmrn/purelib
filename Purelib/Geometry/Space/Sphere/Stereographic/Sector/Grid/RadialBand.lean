module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.RadialNeighborhood
public import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Ring.IntCast
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Original grid radial-band support

The width determines an integer radius for the original crossing word. Small
grids and wide bands retain the entire original square word instead.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Rational.Grid
open Fraction.Order

/-- The actual center of an original square, in the positive unit quadrant. -/
@[expose] def squareCenter {n : Nat} (index : Index n) : Purelib.Geometry.Plane.Point Rational :=
  ⟨Unit.midpoint n index.1, Unit.midpoint n index.2⟩

/-- Compute a radius that rounds the requested rational width upward. -/
@[expose] def bandRadius (n : Nat) (delta : Rational) : Nat :=
  Rounding.Floor.ceilNat (2 * (n : Rational) * delta + 8)

/-- A nonnegative width lies below the computed integer radius with its fixed margin. -/
theorem bandRadius_bound (n : Nat) {delta : Rational} (nonnegative : 0 ≤ delta) :
    2 * (n : Rational) * delta + 8 ≤ (bandRadius n delta : Rational) := by
  apply Rounding.Floor.le_natCast_ceilNat_of_nonneg
  have countNonnegative : (0 : Rational) ≤ (n : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have productNonnegative : (0 : Rational) ≤ 2 * (n : Rational) * delta :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) countNonnegative) nonnegative
  have sum := Arithmetic.add_le_add_direct productNonnegative
    (show (0 : Rational) ≤ 8 by decide)
  change (0 : Rational) ≤ 2 * (n : Rational) * delta + 8 at sum
  exact sum

/-- A nonnegative rational's natural ceiling lies strictly below its successor. -/
private theorem ceilNat_lt_add_one (source : Rational) (nonnegative : 0 ≤ source) :
    (Rounding.Floor.ceilNat source : Rational) < source + 1 := by
  have ceilNonnegative : (0 : Int) ≤ Rounding.Floor.ceil source := by
    apply (Fraction.Cast.Order.intCast_le_intCast_iff_direct 0 _).mp
    change (0 : Rational) ≤ (Rounding.Floor.ceil source : Rational)
    exact nonnegative.trans (Rounding.Floor.le_intCast_ceil source)
  have castEq : ((Rounding.Floor.ceil source).toNat : Int) = Rounding.Floor.ceil source := by
    cases h : Rounding.Floor.ceil source with
    | ofNat value => rfl
    | negSucc value =>
      rw [h] at ceilNonnegative
      cases ceilNonnegative
  have rationalCast : (Rounding.Floor.ceilNat source : Rational) =
      (Rounding.Floor.ceil source : Rational) := by
    change ((Rounding.Floor.ceil source).toNat : Rational) = _
    rw [← Int.cast_natCast, castEq]
  have floorCast : (Rounding.Floor.floor (-source) : Rational) =
      -(Rounding.Floor.ceil source : Rational) := by
    have negCast : ((-Rounding.Floor.floor (-source) : Int) : Rational) =
        -(Rounding.Floor.floor (-source) : Rational) :=
      Purelib.Algebra.Ring.IntCast.neg _
    rw [Rounding.Floor.ceil, negCast, neg_neg]
  have floorBound : -source < -(Rounding.Floor.ceil source : Rational) + 1 := by
    calc
      -source < ((Rounding.Floor.floor (-source) + 1 : Int) : Rational) :=
        Rounding.Floor.lt_intCast_floor_add_one (-source)
      _ = -(Rounding.Floor.ceil source : Rational) + 1 := by
        rw [Purelib.Algebra.Ring.IntCast.add, floorCast]
        rfl
  rw [rationalCast]
  calc
    (Rounding.Floor.ceil source : Rational) =
        -source + (source + (Rounding.Floor.ceil source : Rational)) := by ring1
    _ < (-(Rounding.Floor.ceil source : Rational) + 1) +
        (source + (Rounding.Floor.ceil source : Rational)) :=
      Arithmetic.add_lt_add_right_direct floorBound _
    _ = source + 1 := by ring1

/-- The computed width radius is less than the unrounded value plus one. -/
theorem bandRadius_lt (n : Nat) {delta : Rational} (nonnegative : 0 ≤ delta) :
    (bandRadius n delta : Rational) < 2 * (n : Rational) * delta + 9 := by
  have countNonnegative : (0 : Rational) ≤ (n : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have productNonnegative : (0 : Rational) ≤ 2 * (n : Rational) * delta :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) countNonnegative) nonnegative
  have sourceNonnegative : (0 : Rational) ≤ 2 * (n : Rational) * delta + 8 :=
    Arithmetic.add_le_add_direct productNonnegative (show (0 : Rational) ≤ 8 by decide)
  calc
    (bandRadius n delta : Rational) < (2 * (n : Rational) * delta + 8) + 1 :=
      ceilNat_lt_add_one _ sourceNonnegative
    _ = 2 * (n : Rational) * delta + 9 := by ring1

/-- The computed radius pays the width after scaling by the original denominator. -/
private theorem scaled_width_le_bandRadius (n : Nat) {delta : Rational} (nonnegative : 0 ≤ delta) :
    delta * (n : Rational) ≤ (bandRadius n delta : Rational) := by
  have countNonnegative : (0 : Rational) ≤ (n : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have productNonnegative : (0 : Rational) ≤ (n : Rational) * delta :=
    Arithmetic.mul_nonneg_direct countNonnegative nonnegative
  have extraNonnegative : (0 : Rational) ≤ (n : Rational) * delta + 8 :=
    Arithmetic.add_le_add_direct productNonnegative (show (0 : Rational) ≤ 8 by decide)
  have enlarged := Arithmetic.add_le_add_direct
    (show (n : Rational) * delta ≤ (n : Rational) * delta from le_rfl) extraNonnegative
  calc
    delta * (n : Rational) = (n : Rational) * delta + 0 := by ring1
    _ ≤ (n : Rational) * delta + ((n : Rational) * delta + 8) := enlarged
    _ = 2 * (n : Rational) * delta + 8 := by ring1
    _ ≤ (bandRadius n delta : Rational) := bandRadius_bound n nonnegative

/-- Scaling an original midpoint by the grid denominator reads its half-integer index. -/
private theorem midpoint_scaled {n : Nat} (positive : 0 < n) (index : Fin n) :
    Unit.midpoint n index * (n : Rational) = (index.val : Rational) + 1 / 2 := by
  have nonzero := (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  rw [Unit.midpoint, add_mul, Unit.node_scaled positive index.castSucc,
    Fraction.Field.div_mul_cancel_of_ne (1 / 2 : Rational) (n : Rational) nonzero]
  rfl

/-- Moving a large nonnegative coordinate outward by the radius deficit reaches the unit circle.

The first coordinate is at least one half, and the nonnegative displacement
pays the entire deficit in the original squared radius.
-/
private theorem radial_increment (x y delta displacement : Rational)
    (large : 1 / 2 ≤ x) (nonnegative : 0 ≤ displacement) (paid : delta ≤ displacement)
    (band : 1 - delta ≤ x * x + y * y) :
    1 ≤ (x + displacement) * (x + displacement) + y * y := by
  have twiceLarge : (1 : Rational) ≤ 2 * x := by
    calc
      (1 : Rational) = 2 * (1 / 2 : Rational) := by decide
      _ ≤ 2 * x := Arithmetic.mul_le_mul_of_nonneg_left_direct large (by decide)
  have growth : displacement ≤ 2 * x * displacement := by
    calc
      displacement = (1 : Rational) * displacement := by ring1
      _ ≤ (2 * x) * displacement :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct twiceLarge nonnegative
  have displacementSquare : (0 : Rational) ≤ displacement * displacement :=
    Arithmetic.mul_nonneg_direct nonnegative nonnegative
  have growthWithSquare := Arithmetic.add_le_add_direct growth displacementSquare
  have sufficient : displacement ≤ 2 * x * displacement + displacement * displacement := by
    calc
      displacement = displacement + 0 := by ring1
      _ ≤ 2 * x * displacement + displacement * displacement := growthWithSquare
  calc
    (1 : Rational) = (1 - delta) + delta := by ring1
    _ ≤ (x * x + y * y) + displacement :=
      Arithmetic.add_le_add_direct band paid
    _ ≤ (x * x + y * y) + (2 * x * displacement + displacement * displacement) :=
      Arithmetic.add_le_add_direct le_rfl sufficient
    _ = (x + displacement) * (x + displacement) + y * y := by ring1

/-- A point in the inner half of the unit disk has a coordinate at least one half. -/
private theorem center_large_coordinate {n : Nat} (positive : 0 < n) (index : Index n)
    (delta : Rational) (narrow : delta ≤ 1 / 2)
    (band : 1 - delta ≤ (squareCenter index).x * (squareCenter index).x +
      (squareCenter index).y * (squareCenter index).y) :
    1 / 2 ≤ (squareCenter index).x ∨ 1 / 2 ≤ (squareCenter index).y := by
  let x := (squareCenter index).x
  let y := (squareCenter index).y
  have xNonnegative : 0 ≤ x := (Unit.midpoint_bounds positive index.1).1
  have yNonnegative : 0 ≤ y := (Unit.midpoint_bounds positive index.2).1
  have radiusHalf : (1 / 2 : Rational) ≤ x * x + y * y := by
    calc
      (1 / 2 : Rational) = 1 - 1 / 2 := by decide
      _ ≤ 1 - delta := Arithmetic.sub_le_sub_left_direct narrow 1
      _ ≤ x * x + y * y := band
  by_cases xLarge : (1 / 2 : Rational) ≤ x
  · exact Or.inl xLarge
  · by_cases yLarge : (1 / 2 : Rational) ≤ y
    · exact Or.inr yLarge
    · have xSmall := Arithmetic.lt_of_not_ge_direct xLarge
      have ySmall := Arithmetic.lt_of_not_ge_direct yLarge
      have xSquare : x * x < (1 / 2 : Rational) * (1 / 2) := by
        have weak := Arithmetic.mul_le_mul_of_nonneg_right_direct xSmall.le xNonnegative
        have strict := Arithmetic.mul_lt_mul_of_pos_left_direct
          (show (0 : Rational) < 1 / 2 by decide) xSmall
        exact weak.trans_lt strict
      have ySquare : y * y < (1 / 2 : Rational) * (1 / 2) := by
        have weak := Arithmetic.mul_le_mul_of_nonneg_right_direct ySmall.le yNonnegative
        have strict := Arithmetic.mul_lt_mul_of_pos_left_direct
          (show (0 : Rational) < 1 / 2 by decide) ySmall
        exact weak.trans_lt strict
      have impossible : (1 / 2 : Rational) < 1 / 2 := by
        calc
          (1 / 2 : Rational) ≤ x * x + y * y := radiusHalf
          _ < (1 / 2 : Rational) * (1 / 2) + (1 / 2 : Rational) * (1 / 2) :=
            Arithmetic.add_lt_add_direct xSquare ySquare
          _ = 1 / 2 := by decide
      exact False.elim (lt_irrefl _ impossible)

/-- A square whose original midpoint is in the unit disk has its lower corner in the disk. -/
private theorem lower_corner_of_center {n : Nat} (positive : 0 < n) (index : Index n)
    (disk : (squareCenter index).x * (squareCenter index).x +
      (squareCenter index).y * (squareCenter index).y ≤ 1) :
    index.1.val * index.1.val + index.2.val * index.2.val ≤ n * n := by
  let x := Unit.midpoint n index.1
  let y := Unit.midpoint n index.2
  have nPositive := Fraction.Cast.Order.natCast_pos_direct positive
  have firstZero : (0 : Rational) ≤ (index.1.val : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have secondZero : (0 : Rational) ≤ (index.2.val : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have firstBound : (index.1.val : Rational) ≤ x * (n : Rational) := by
    rw [midpoint_scaled positive index.1]
    have sum := Arithmetic.add_le_add_direct
      (show (index.1.val : Rational) ≤ index.1.val from le_rfl)
      (show (0 : Rational) ≤ 1 / 2 by decide)
    exact (show (index.1.val : Rational) = index.1.val + 0 by ring1).trans_le sum
  have secondBound : (index.2.val : Rational) ≤ y * (n : Rational) := by
    rw [midpoint_scaled positive index.2]
    have sum := Arithmetic.add_le_add_direct
      (show (index.2.val : Rational) ≤ index.2.val from le_rfl)
      (show (0 : Rational) ≤ 1 / 2 by decide)
    exact (show (index.2.val : Rational) = index.2.val + 0 by ring1).trans_le sum
  have firstSquare := Arithmetic.mul_le_mul_direct
    firstBound firstBound firstZero (firstZero.trans firstBound)
  have secondSquare := Arithmetic.mul_le_mul_direct
    secondBound secondBound secondZero (secondZero.trans secondBound)
  have scaledDisk := Arithmetic.mul_le_mul_of_nonneg_right_direct disk
    (Arithmetic.mul_nonneg_direct nPositive.le nPositive.le)
  apply Fraction.Cast.Order.natCast_le_iff_direct.mp
  calc
    ((index.1.val * index.1.val + index.2.val * index.2.val : Nat) : Rational) =
        (index.1.val : Rational) * index.1.val + (index.2.val : Rational) * index.2.val := by
      rw [Fraction.Cast.natCast_add_direct, Fraction.Cast.natCast_mul_direct,
        Fraction.Cast.natCast_mul_direct]
    _ ≤ (x * (n : Rational)) * (x * (n : Rational)) +
        (y * (n : Rational)) * (y * (n : Rational)) :=
      Arithmetic.add_le_add_direct firstSquare secondSquare
    _ = ((squareCenter index).x * (squareCenter index).x +
        (squareCenter index).y * (squareCenter index).y) * ((n : Rational) * n) := by
      change (x * (n : Rational)) * (x * n) + (y * n) * (y * n) =
        (x * x + y * y) * ((n : Rational) * n)
      ring1
    _ ≤ (1 : Rational) * ((n : Rational) * n) := scaledDisk
    _ = ((n * n : Nat) : Rational) := by
      rw [Fraction.Cast.natCast_mul_direct]
      ring1

/-- A full-radius outward row endpoint passes the circle when the horizontal center is large.

The endpoint must still be an original grid column. Its exact integer corner
test follows from the center's squared-radius deficit and the computed radius.
-/
private theorem upper_corner_of_row_radius {n : Nat} (positive : 0 < n) (index : Index n)
    (delta : Rational) (nonnegative : 0 ≤ delta) (last : Fin n)
    (endpoint : last.val = index.1.val + bandRadius n delta)
    (large : 1 / 2 ≤ (squareCenter index).x)
    (band : 1 - delta ≤ (squareCenter index).x * (squareCenter index).x +
      (squareCenter index).y * (squareCenter index).y) :
    n * n ≤ (last.val + 1) * (last.val + 1) + (index.2.val + 1) * (index.2.val + 1) := by
  let x := Unit.midpoint n index.1
  let y := Unit.midpoint n index.2
  have positiveR := Fraction.Cast.Order.natCast_pos_direct positive
  have xNonnegative : (0 : Rational) ≤ x := (Unit.midpoint_bounds positive index.1).1
  have yNonnegative : (0 : Rational) ≤ y := (Unit.midpoint_bounds positive index.2).1
  have shiftedNonnegative : (0 : Rational) ≤ x + delta :=
    Arithmetic.add_le_add_direct xNonnegative nonnegative
  have scaledXNonnegative : (0 : Rational) ≤ (x + delta) * (n : Rational) :=
    Arithmetic.mul_nonneg_direct shiftedNonnegative positiveR.le
  have scaledYNonnegative : (0 : Rational) ≤ y * (n : Rational) :=
    Arithmetic.mul_nonneg_direct yNonnegative positiveR.le
  have scaledXUpper : (x + delta) * (n : Rational) ≤ ((last.val + 1 : Nat) : Rational) := by
    have sumBound := Arithmetic.add_le_add_direct
      (show (1 / 2 : Rational) ≤ 1 by decide) (scaled_width_le_bandRadius n nonnegative)
    have translated := Arithmetic.add_le_add_direct
      (show (index.1.val : Rational) ≤ index.1.val from le_rfl) sumBound
    calc
      (x + delta) * (n : Rational) = (index.1.val : Rational) + (1 / 2 + delta * n) := by
        rw [add_mul, midpoint_scaled positive index.1]
        ring1
      _ ≤ (index.1.val : Rational) + (1 + (bandRadius n delta : Rational)) := translated
      _ = ((last.val + 1 : Nat) : Rational) := by
        rw [endpoint, Fraction.Cast.natCast_add_direct, Fraction.Cast.natCast_add_direct]
        ring1
  have scaledYUpper : y * (n : Rational) ≤ ((index.2.val + 1 : Nat) : Rational) := by
    rw [midpoint_scaled positive index.2, Fraction.Cast.natCast_add_direct]
    exact Arithmetic.add_le_add_direct le_rfl (by decide)
  have xSquare := Arithmetic.mul_le_mul_direct scaledXUpper scaledXUpper
    scaledXNonnegative (scaledXNonnegative.trans scaledXUpper)
  have ySquare := Arithmetic.mul_le_mul_direct scaledYUpper scaledYUpper
    scaledYNonnegative (scaledYNonnegative.trans scaledYUpper)
  have reached := radial_increment x y delta delta large nonnegative le_rfl band
  have scaledReached := Arithmetic.mul_le_mul_of_nonneg_right_direct reached
    (Arithmetic.mul_nonneg_direct positiveR.le positiveR.le)
  apply Fraction.Cast.Order.natCast_le_iff_direct.mp
  calc
    ((n * n : Nat) : Rational) = (1 : Rational) * ((n : Rational) * n) := by
      rw [Fraction.Cast.natCast_mul_direct]
      ring1
    _ ≤ ((x + delta) * (x + delta) + y * y) * ((n : Rational) * n) := scaledReached
    _ = ((x + delta) * (n : Rational)) * ((x + delta) * n) +
        (y * n) * (y * n) := by ring1
    _ ≤ ((last.val + 1 : Nat) : Rational) * ((last.val + 1 : Nat) : Rational) +
        ((index.2.val + 1 : Nat) : Rational) * ((index.2.val + 1 : Nat) : Rational) :=
      Arithmetic.add_le_add_direct xSquare ySquare
    _ = (((last.val + 1) * (last.val + 1) +
        (index.2.val + 1) * (index.2.val + 1) : Nat) : Rational) := by
      rw [Fraction.Cast.natCast_add_direct ((last.val + 1) * (last.val + 1))
          ((index.2.val + 1) * (index.2.val + 1)),
        Fraction.Cast.natCast_mul_direct (last.val + 1) (last.val + 1),
        Fraction.Cast.natCast_mul_direct (index.2.val + 1) (index.2.val + 1)]

/-- Use the actual crossing neighborhood in the narrow, sufficiently fine case. -/
@[expose] def bandSquares {n : Nat} (grid : BoundaryGrid n) (delta : Rational) : List (Index n) :=
  if 4 ≤ n ∧ delta ≤ 1 / 2 then radialNeighborhood grid (bandRadius n delta)
  else squares n

/-- Count the retained original square occurrences using their actual square area. -/
@[expose] def bandArea {n : Nat} (grid : BoundaryGrid n) (delta : Rational) : Rational :=
  ((bandSquares grid delta).length : Rational) * area n

/-- The fallback is exactly the complete original square word. -/
theorem bandSquares_fallback {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fallback : ¬ (4 ≤ n ∧ delta ≤ 1 / 2)) : bandSquares grid delta = squares n := by
  exact ite_eq_right fallback

/-- The fallback counts the actual original squares, including every boundary square. -/
theorem bandSquares_fallback_length {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fallback : ¬ (4 ≤ n ∧ delta ≤ 1 / 2)) :
    (bandSquares grid delta).length = n * n := by
  rw [bandSquares_fallback grid delta fallback, squares_length]

/-- The full-grid fallback pays exactly for its original square occurrences. -/
theorem bandArea_fallback {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fallback : ¬ (4 ≤ n ∧ delta ≤ 1 / 2)) :
    bandArea grid delta = ((n * n : Nat) : Rational) * area n := by
  unfold bandArea
  rw [bandSquares_fallback_length grid delta fallback]

/-- Every original square occurs in the full-grid fallback. -/
theorem mem_bandSquares_fallback {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fallback : ¬ (4 ≤ n ∧ delta ≤ 1 / 2)) (index : Index n) :
    index ∈ bandSquares grid delta := by
  rw [bandSquares_fallback grid delta fallback]
  exact squares_complete index

/-- Find a crossing in a bounded row segment with the given endpoint tests. -/
private theorem crossing_forward (n j fuel : Nat) : ∀ i : Nat,
    i * i + j * j ≤ n * n →
    n * n ≤ (i + fuel + 1) * (i + fuel + 1) + (j + 1) * (j + 1) →
    ∃ k, i ≤ k ∧ k ≤ i + fuel ∧
      k * k + j * j ≤ n * n ∧ n * n ≤ (k + 1) * (k + 1) + (j + 1) * (j + 1) := by
  induction fuel with
  | zero =>
      intro i lower upper
      exact ⟨i, Nat.le_refl _, Nat.le_refl _, lower, by simpa only [Nat.add_zero] using upper⟩
  | succ fuel ih =>
      intro i lower upper
      by_cases found : n * n ≤ (i + 1) * (i + 1) + (j + 1) * (j + 1)
      · exact ⟨i, Nat.le_refl _, Nat.le_add_right _ _, lower, found⟩
      · have squareBound : j * j ≤ (j + 1) * (j + 1) :=
          Nat.mul_self_le_mul_self (Nat.le_succ j)
        have nextLower : (i + 1) * (i + 1) + j * j ≤ n * n := by omega0
        have nextUpper : n * n ≤
            (i + 1 + fuel + 1) * (i + 1 + fuel + 1) + (j + 1) * (j + 1) := by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_succ] using upper
        obtain ⟨k, start, finish, below, above⟩ := ih (i + 1) nextLower nextUpper
        exact ⟨k, by omega0, by omega0, below, above⟩

/-- The original row segment contains a crossing when its endpoint tests straddle the circle.

The returned square retains the original row and lies between the supplied
original column indices, including endpoint ties.
-/
private theorem crossing_between {n : Nat} (first last row : Fin n) (ordered : first.val ≤ last.val)
    (lower : first.val * first.val + row.val * row.val ≤ n * n)
    (upper : n * n ≤ (last.val + 1) * (last.val + 1) + (row.val + 1) * (row.val + 1)) :
    ∃ column : Fin n, first.val ≤ column.val ∧ column.val ≤ last.val ∧ Crossing (column, row) := by
  obtain ⟨k, start, finish, below, above⟩ :=
    crossing_forward n row.val (last.val - first.val) first.val lower (by
      have exactEnd : first.val + (last.val - first.val) = last.val := by omega0
      rw [exactEnd]
      exact upper)
  have bound : k < n := by have h := last.isLt; omega0
  refine ⟨⟨k, bound⟩, start, ?_, below, above⟩
  change k ≤ last.val
  omega0

/-- An original square belongs to the band word when a bounded outward row segment straddles the circle.

The segment begins at the target column and ends at an original column within
the computed radius. Both endpoint tests use the original grid corner indices.
-/
private theorem mem_bandSquares_of_row_segment {n : Nat} (grid : BoundaryGrid n)
    (delta : Rational) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2)
    (target : Index n) (last : Fin n) (ordered : target.1.val ≤ last.val)
    (distance : last.val ≤ target.1.val + bandRadius n delta)
    (lower : target.1.val * target.1.val + target.2.val * target.2.val ≤ n * n)
    (upper : n * n ≤ (last.val + 1) * (last.val + 1) +
      (target.2.val + 1) * (target.2.val + 1)) : target ∈ bandSquares grid delta := by
  obtain ⟨column, start, finish, crossing⟩ := crossing_between target.1 last target.2 ordered lower upper
  have cached : (column, target.2) ∈ grid.circleCells := by
    rw [grid.circleCells_eq, grid.cells_eq]
    exact (mem_crossings _).mpr crossing
  rw [bandSquares, ite_eq_left ⟨fine, narrow⟩]
  apply mem_radialNeighborhood_horizontal grid (bandRadius n delta) (column, target.2) target cached
  · rfl
  · change target.1.val ≤ column.val + bandRadius n delta
    omega0
  · change column.val ≤ target.1.val + bandRadius n delta
    omega0

/-- The same bounded endpoint test selects a crossing along an original column. -/
private theorem mem_bandSquares_of_column_segment {n : Nat} (grid : BoundaryGrid n)
    (delta : Rational) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2)
    (target : Index n) (last : Fin n) (ordered : target.2.val ≤ last.val)
    (distance : last.val ≤ target.2.val + bandRadius n delta)
    (lower : target.1.val * target.1.val + target.2.val * target.2.val ≤ n * n)
    (upper : n * n ≤ (target.1.val + 1) * (target.1.val + 1) +
      (last.val + 1) * (last.val + 1)) : target ∈ bandSquares grid delta := by
  have lowerSwap : target.2.val * target.2.val + target.1.val * target.1.val ≤ n * n := by
    rw [Nat.add_comm]
    exact lower
  have upperSwap : n * n ≤ (last.val + 1) * (last.val + 1) +
      (target.1.val + 1) * (target.1.val + 1) := by
    rw [Nat.add_comm]
    exact upper
  obtain ⟨row, start, finish, crossing⟩ :=
    crossing_between target.2 last target.1 ordered lowerSwap upperSwap
  have crossingSwap : Crossing (target.1, row) := by
    constructor
    · rw [Nat.add_comm]
      exact crossing.1
    · rw [Nat.add_comm]
      exact crossing.2
  have cached : (target.1, row) ∈ grid.circleCells := by
    rw [grid.circleCells_eq, grid.cells_eq]
    exact (mem_crossings _).mpr crossingSwap
  rw [bandSquares, ite_eq_left ⟨fine, narrow⟩]
  apply mem_radialNeighborhood_vertical grid (bandRadius n delta) (target.1, row) target cached
  · rfl
  · change target.2.val ≤ row.val + bandRadius n delta
    omega0
  · change row.val ≤ target.2.val + bandRadius n delta
    omega0

/-- A band center with large horizontal coordinate has a bounded crossing on its row. -/
private theorem mem_bandSquares_of_large_x {n : Nat} (grid : BoundaryGrid n)
    (delta : Rational) (nonnegative : 0 ≤ delta) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2)
    (target : Index n) (large : 1 / 2 ≤ (squareCenter target).x)
    (band : 1 - delta ≤ (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y)
    (disk : (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y ≤ 1) :
    target ∈ bandSquares grid delta := by
  have lower := lower_corner_of_center grid.positive target disk
  by_cases fits : target.1.val + bandRadius n delta < n
  · let last : Fin n := ⟨target.1.val + bandRadius n delta, fits⟩
    have upper := upper_corner_of_row_radius grid.positive target delta nonnegative last rfl large band
    apply mem_bandSquares_of_row_segment grid delta fine narrow target last
    · change target.1.val ≤ target.1.val + bandRadius n delta
      omega0
    · change target.1.val + bandRadius n delta ≤ target.1.val + bandRadius n delta
      exact Nat.le_refl _
    · exact lower
    · exact upper
  · have lastBound : n - 1 < n := by have p := grid.positive; omega0
    let last : Fin n := ⟨n - 1, lastBound⟩
    have endEq : last.val + 1 = n := by
      change n - 1 + 1 = n
      have p := grid.positive
      omega0
    apply mem_bandSquares_of_row_segment grid delta fine narrow target last
    · change target.1.val ≤ n - 1
      have bound := target.1.isLt
      omega0
    · change n - 1 ≤ target.1.val + bandRadius n delta
      omega0
    · exact lower
    · rw [endEq]
      exact Nat.le_add_right _ _

/-- A band center with large vertical coordinate has a bounded crossing on its column. -/
private theorem mem_bandSquares_of_large_y {n : Nat} (grid : BoundaryGrid n)
    (delta : Rational) (nonnegative : 0 ≤ delta) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2)
    (target : Index n) (large : 1 / 2 ≤ (squareCenter target).y)
    (band : 1 - delta ≤ (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y)
    (disk : (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y ≤ 1) :
    target ∈ bandSquares grid delta := by
  have lower := lower_corner_of_center grid.positive target disk
  by_cases fits : target.2.val + bandRadius n delta < n
  · let last : Fin n := ⟨target.2.val + bandRadius n delta, fits⟩
    have swappedBand : 1 - delta ≤ (squareCenter (target.2, target.1)).x *
        (squareCenter (target.2, target.1)).x + (squareCenter (target.2, target.1)).y *
        (squareCenter (target.2, target.1)).y := by
      change 1 - delta ≤ (squareCenter target).y * (squareCenter target).y +
        (squareCenter target).x * (squareCenter target).x
      rw [add_comm]
      exact band
    have upper := upper_corner_of_row_radius grid.positive (target.2, target.1) delta nonnegative
      last rfl large swappedBand
    have upperSwap : n * n ≤ (target.1.val + 1) * (target.1.val + 1) +
        (last.val + 1) * (last.val + 1) := by
      rw [Nat.add_comm]
      exact upper
    apply mem_bandSquares_of_column_segment grid delta fine narrow target last
    · change target.2.val ≤ target.2.val + bandRadius n delta
      omega0
    · change target.2.val + bandRadius n delta ≤ target.2.val + bandRadius n delta
      exact Nat.le_refl _
    · exact lower
    · exact upperSwap
  · have lastBound : n - 1 < n := by have p := grid.positive; omega0
    let last : Fin n := ⟨n - 1, lastBound⟩
    have endEq : last.val + 1 = n := by
      change n - 1 + 1 = n
      have p := grid.positive
      omega0
    apply mem_bandSquares_of_column_segment grid delta fine narrow target last
    · change target.2.val ≤ n - 1
      have bound := target.2.isLt
      omega0
    · change n - 1 ≤ target.2.val + bandRadius n delta
      omega0
    · exact lower
    · rw [endEq, Nat.add_comm]
      exact Nat.le_add_right _ _

/-- Every original square centered in the requested unit-disk band occurs in the retained word.

Fine narrow grids use the actual crossing neighborhood. The remaining requests
retain the complete original square word, including boundary and tie cases.
-/
theorem mem_bandSquares_of_center {n : Nat} (grid : BoundaryGrid n)
    (delta : Rational) (nonnegative : 0 ≤ delta) (target : Index n)
    (band : 1 - delta ≤ (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y)
    (disk : (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y ≤ 1) :
    target ∈ bandSquares grid delta := by
  by_cases selected : 4 ≤ n ∧ delta ≤ 1 / 2
  · rcases center_large_coordinate grid.positive target delta selected.2 band with large | large
    · exact mem_bandSquares_of_large_x grid delta nonnegative selected.1 selected.2 target large band disk
    · exact mem_bandSquares_of_large_y grid delta nonnegative selected.1 selected.2 target large band disk
  · exact mem_bandSquares_fallback grid delta selected target

/-- A fine narrow band center occurs in the actual retained crossing neighborhood. -/
theorem mem_radialNeighborhood_of_center {n : Nat} (grid : BoundaryGrid n)
    (delta : Rational) (nonnegative : 0 ≤ delta) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2)
    (target : Index n)
    (band : 1 - delta ≤ (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y)
    (disk : (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y ≤ 1) :
    target ∈ radialNeighborhood grid (bandRadius n delta) := by
  have member := mem_bandSquares_of_center grid delta nonnegative target band disk
  rw [bandSquares, ite_eq_left ⟨fine, narrow⟩] at member
  exact member

/-- In the narrow case the retained word has the original crossing occurrence bound. -/
theorem bandSquares_length_le {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) :
    (bandSquares grid delta).length ≤ 8 * n * (2 * bandRadius n delta + 1) := by
  rw [bandSquares, ite_eq_left ⟨fine, narrow⟩]
  exact radialNeighborhood_length_le grid _

/-- The narrow-band occurrence payment uses the actual square area and computed radius. -/
theorem bandArea_le {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) :
    bandArea grid delta ≤ ((8 * n * (2 * bandRadius n delta + 1) : Nat) : Rational) * area n := by
  have positive := Fraction.Cast.Order.natCast_pos_direct grid.positive
  have meshNonnegative : (0 : Rational) ≤ 1 / (n : Rational) :=
    Fraction.Order.Field.div_nonneg_direct (by decide) positive.le
  have areaNonnegative : (0 : Rational) ≤ area n :=
    Arithmetic.mul_nonneg_direct meshNonnegative meshNonnegative
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Cast.Order.natCast_le_direct (bandSquares_length_le grid delta fine narrow))
    areaNonnegative

/-- The narrow-band payment is bounded by the radius-dependent number of mesh widths. -/
theorem bandArea_le_mesh {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) :
    bandArea grid delta ≤ (8 * (2 * (bandRadius n delta : Rational) + 1)) / (n : Rational) := by
  have positive := Fraction.Cast.Order.natCast_pos_direct grid.positive
  have cancel := Fraction.Field.mul_inv_cancel (n : Rational) positive.ne'
  calc
    bandArea grid delta ≤ ((8 * n * (2 * bandRadius n delta + 1) : Nat) : Rational) * area n :=
      bandArea_le grid delta fine narrow
    _ = (8 : Rational) * (2 * (bandRadius n delta : Rational) + 1) *
        ((n : Rational) * (n : Rational)⁻¹) * (n : Rational)⁻¹ := by
      rw [Fraction.Cast.natCast_mul_direct (8 * n) (2 * bandRadius n delta + 1),
        Fraction.Cast.natCast_mul_direct 8 n,
        Fraction.Cast.natCast_add_direct (2 * bandRadius n delta) 1,
        Fraction.Cast.natCast_mul_direct 2 (bandRadius n delta)]
      dsimp only [area]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (8 * (2 * (bandRadius n delta : Rational) + 1)) / (n : Rational) := by
      rw [cancel, Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The rational ceiling gives the explicit width and mesh-size area payment.

This bounds the multiplicity-counted original crossing word for nonnegative
widths at most one half and original grids with at least four intervals.
-/
theorem bandArea_le_width {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (nonnegative : 0 ≤ delta) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) :
    bandArea grid delta ≤ 32 * delta + 152 / (n : Rational) := by
  have positive := Fraction.Cast.Order.natCast_pos_direct grid.positive
  have inverseNonnegative : (0 : Rational) ≤ (n : Rational)⁻¹ :=
    (Fraction.Order.Field.inv_pos_direct positive).le
  have twice := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (bandRadius_lt n nonnegative).le (show (0 : Rational) ≤ 2 by decide)
  have shifted := Arithmetic.add_le_add_direct twice
    (show (1 : Rational) ≤ 1 from le_rfl)
  have numerator := Arithmetic.mul_le_mul_of_nonneg_left_direct shifted
    (show (0 : Rational) ≤ 8 by decide)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct numerator inverseNonnegative
  have cancel := Fraction.Field.mul_inv_cancel (n : Rational) positive.ne'
  calc
    bandArea grid delta ≤ (8 * (2 * (bandRadius n delta : Rational) + 1)) / (n : Rational) :=
      bandArea_le_mesh grid delta fine narrow
    _ ≤ (8 * (2 * (2 * (n : Rational) * delta + 9) + 1)) / (n : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      exact scaled
    _ = 32 * delta + 152 / (n : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = 32 * delta * ((n : Rational) * (n : Rational)⁻¹) + 152 * (n : Rational)⁻¹ := by ring1
        _ = _ := by rw [cancel]; ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
