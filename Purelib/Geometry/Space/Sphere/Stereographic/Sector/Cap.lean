module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.RationalFunctions.Curve.Canonical.Circle.Inverse
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Rational chord caps of the original chart sectors

Each original sector splits into its center-and-axes triangle and a curved
cap beyond the axis chord. A fixed original unit-axis endpoint is already
one root of each chord's circle intersection, so the other intersection is
rational. Original rational cap points therefore have an explicit rational
chord preimage, without a radial square root.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Gaussian

/-- Restrict the same original sector to the actual cap beyond its two unit axes' chord. -/
@[expose] def Contains (index : Quadrant) (point : Point Rational) : Prop :=
  Sector.Contains index point ∧ 1 ≤ (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y

/-- Decide the same actual disk, quadrant and chord-side comparisons. -/
instance containsDecidable (index : Quadrant) (point : Point Rational) : Decidable (Contains index point) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every original sector point belongs to the original axis triangle or the actual curved cap. -/
theorem sector_cover (index : Quadrant) (point : Point Rational) (inside : Sector.Contains index point) :
    Triangle.Contains index point ∨ Contains index point := by
  rcases Fraction.Order.Basic.le_total
      ((Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y) 1 with triangle | cap
  · exact Or.inl ⟨inside, triangle⟩
  · exact Or.inr ⟨inside, cap⟩

/-- The two actual pieces meet exactly along their shared original axis chord. -/
theorem intersection (index : Quadrant) (point : Point Rational)
    (triangle : Triangle.Contains index point) (cap : Contains index point) :
    (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y = 1 :=
  Fraction.Order.Basic.le_antisymm _ _ triangle.2 cap.2

/-- The actual original chord contraction retains its original unit axis and same stored quarter-arc point. -/
@[expose] def parameterize (boundaries : Boundaries) (index : Quadrant) (scale time : Rational) : Point Rational :=
  Affine.affineCombination (1 - scale) (Quadrant.axis index) scale (boundaries.point index 1 time)

/-- Read the same actual chord contraction in its original inverse-rotated coordinates. -/
theorem parameterize_readback (boundaries : Boundaries) (index : Quadrant) (scale time : Rational) :
    parameterize boundaries index scale time = Quadrant.rotate index
      ⟨1 - scale + scale * (1 - time ^ 2) / (time ^ 2 + 1), scale * (2 * time) / (time ^ 2 + 1)⟩ := by
  rewrite [parameterize, boundaries.arc_coordinates]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Affine.affineCombination, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> apply Point.ext <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- At zero chord scale the actual cap map reads its same fixed original axis endpoint. -/
theorem parameterize_zero (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    parameterize boundaries index 0 time = Quadrant.axis index := by
  dsimp only [parameterize, Affine.affineCombination]
  apply Point.ext <;> ring1

/-- At unit chord scale the actual cap map reads the same original stored quarter-circle boundary. -/
theorem parameterize_one (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    parameterize boundaries index 1 time = boundaries.point index 1 time := by
  dsimp only [parameterize, Affine.affineCombination]
  apply Point.ext <;> ring1

/-- The initial original circle endpoint contracts to the same original cap axis at every scale. -/
theorem parameterize_initial (boundaries : Boundaries) (index : Quadrant) (scale : Rational) :
    parameterize boundaries index scale 0 = Quadrant.axis index := by
  dsimp only [parameterize]
  rewrite [(boundaries.arc_endpoints index).1]
  dsimp only [Affine.affineCombination]
  apply Point.ext <;> ring1

/-- The terminal original circle endpoint sweeps the exact original axis triangle's chord. -/
theorem parameterize_terminal (boundaries : Boundaries) (index : Quadrant) (scale : Rational) :
    parameterize boundaries index scale 1 = Triangle.parameterize index (1 - scale) scale := by
  dsimp only [parameterize]
  rewrite [(boundaries.arc_endpoints index).2]
  dsimp only [Triangle.parameterize, Affine.affineCombination, Affine.affineCombinationThree]
  apply Point.ext <;> ring1

/-- The squared original chord displacement from the fixed unit-axis endpoint. -/
@[expose] def displacementSquared (point : Point Rational) : Rational :=
  (1 - point.x) * (1 - point.x) + point.y * point.y

/-- Compute the other actual circle intersection of the line through the original unit axis and supplied point. -/
@[expose] def exit (point : Point Rational) : Point Rational :=
  let displacement := displacementSquared point
  ⟨1 - 2 * (1 - point.x) * (1 - point.x) / displacement, 2 * (1 - point.x) * point.y / displacement⟩

/-- The original cap point's chord scale uses only its original rational coordinates and pole displacement. -/
@[expose] def scale (point : Point Rational) : Rational := displacementSquared point / (2 * (1 - point.x))

/-- Clearing the original nonzero chord displacement gives both actual circle-intersection coordinate products. -/
theorem exit_products (point : Point Rational) (nonzero : displacementSquared point ≠ 0) :
    (exit point).x * displacementSquared point =
        displacementSquared point - 2 * (1 - point.x) * (1 - point.x) ∧
      (exit point).y * displacementSquared point = 2 * (1 - point.x) * point.y := by
  constructor
  · dsimp only [exit]
    calc
      _ = displacementSquared point -
          (2 * (1 - point.x) * (1 - point.x) / displacementSquared point) * displacementSquared point := by ring1
      _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; rfl
  · exact Fraction.Field.div_mul_cancel_of_ne _ _ nonzero

/-- The genuine second chord intersection has unit radius on the same original nonzero displacement domain. -/
theorem exit_unit (point : Point Rational) (nonzero : displacementSquared point ≠ 0) :
    (exit point).x * (exit point).x + (exit point).y * (exit point).y = 1 := by
  have products := exit_products point nonzero
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
  calc
    _ = ((exit point).x * displacementSquared point) * ((exit point).x * displacementSquared point) +
        ((exit point).y * displacementSquared point) * ((exit point).y * displacementSquared point) := by ring1
    _ = _ := by
      rewrite [products.1, products.2]
      dsimp only [displacementSquared]
      ring1

/-- The actual chord map from the original axis to that rational circle intersection recovers the original point. -/
theorem recover (point : Point Rational) (nonzero : displacementSquared point ≠ 0) (pole : 1 - point.x ≠ 0) :
    Affine.affineCombination (1 - scale point) ⟨1, 0⟩ (scale point) (exit point) = point := by
  have products := exit_products point nonzero
  have two : (2 : Rational) ≠ 0 := by decide
  have denominator := Fraction.Field.mul_ne_zero_direct two pole
  have scaleProduct := Fraction.Field.div_mul_cancel_of_ne (displacementSquared point) (2 * (1 - point.x)) denominator
  change scale point * (2 * (1 - point.x)) = displacementSquared point at scaleProduct
  apply Point.ext
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    dsimp only [Affine.affineCombination]
    calc
      _ = displacementSquared point - scale point * displacementSquared point +
          scale point * ((exit point).x * displacementSquared point) := by ring1
      _ = _ := by
        rewrite [products.1]
        calc
          _ = displacementSquared point - (scale point * (2 * (1 - point.x))) * (1 - point.x) := by ring1
          _ = point.x * displacementSquared point := by rewrite [scaleProduct]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    dsimp only [Affine.affineCombination]
    calc
      _ = scale point * ((exit point).y * displacementSquared point) := by ring1
      _ = _ := by rewrite [products.2]; calc
        _ = (scale point * (2 * (1 - point.x))) * point.y := by ring1
        _ = point.y * displacementSquared point := by rewrite [scaleProduct]; ring1

/-- A coordinate of an actual original unit-disk point is at most one. -/
private theorem coordinate_upper (point : Point Rational)
    (disk : point.x * point.x + point.y * point.y ≤ 1) : point.x ≤ 1 ∧ point.y ≤ 1 := by
  have first := Arithmetic.sq_nonneg_direct point.x
  have second := Arithmetic.sq_nonneg_direct point.y
  rewrite [pow_two] at first second
  have boundFirst := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (point.x * point.x)) second
  have boundSecond := Arithmetic.add_le_add_direct first (Fraction.Order.Basic.le_refl (point.y * point.y))
  have firstZero : point.x * point.x + 0 = point.x * point.x := by ring1
  have secondZero : (0 : Rational) + point.y * point.y = point.y * point.y := by ring1
  rewrite [firstZero] at boundFirst
  rewrite [secondZero] at boundSecond
  constructor
  · apply Arithmetic.le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1)
    rewrite [pow_two, pow_two, Fraction.Field.one_mul]
    exact boundFirst.trans disk
  · apply Arithmetic.le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1)
    rewrite [pow_two, pow_two, Fraction.Field.one_mul]
    exact boundSecond.trans disk

/-- An actual disk point whose first coordinate is one is precisely the original unit-axis endpoint. -/
private theorem axis_of_first (point : Point Rational)
    (disk : point.x * point.x + point.y * point.y ≤ 1) (first : point.x = 1) : point = ⟨1, 0⟩ := by
  have square : point.y ^ 2 ≤ 0 := by
    have translated := Arithmetic.add_le_add_right_direct disk (-1)
    rewrite [first] at translated
    calc
      _ = (1 + point.y * point.y) + -1 := by ring1
      _ ≤ 1 + -1 := translated
      _ = 0 := by ring1
  have zero := Fraction.Order.Basic.le_antisymm _ _ square (Arithmetic.sq_nonneg_direct point.y)
  have second := (Arithmetic.sq_eq_zero_direct point.y).mp zero
  exact Point.ext first second

/-- The actual displacement of a nonterminal chord point is positive. -/
private theorem displacement_positive (point : Point Rational) (gap : 0 < 1 - point.x) :
    0 < displacementSquared point := by
  have first := Arithmetic.mul_pos_direct gap gap
  have second := Arithmetic.sq_nonneg_direct point.y
  rewrite [pow_two] at second
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct first second

/-- The actual circle exit of a cap point lies in the original closed first quadrant. -/
private theorem exit_nonnegative (point : Point Rational) (second : 0 ≤ point.y)
    (cap : 1 ≤ point.x + point.y) (gap : 0 < 1 - point.x) :
    0 ≤ (exit point).x ∧ 0 ≤ (exit point).y := by
  have displacement := displacement_positive point gap
  have ordered : 1 - point.x ≤ point.y := by
    have shifted := Arithmetic.add_le_add_right_direct cap (-point.x)
    calc
      _ = 1 + -point.x := by ring1
      _ ≤ (point.x + point.y) + -point.x := shifted
      _ = point.y := by ring1
  have squares := Arithmetic.mul_le_mul_direct ordered ordered gap.le second
  have numerator : 0 ≤ displacementSquared point - 2 * (1 - point.x) * (1 - point.x) := by
    calc
      0 ≤ point.y * point.y - (1 - point.x) * (1 - point.x) := Arithmetic.sub_nonneg_direct squares
      _ = _ := by dsimp only [displacementSquared]; ring1
  constructor
  · have product := (exit_products point displacement.ne').1
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := displacementSquared point) _ displacement
    rewrite [Fraction.Field.zero_mul_direct, product]
    exact numerator
  · dsimp only [exit]
    exact Fraction.Order.Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) gap.le) second) displacement.le

/-- The original disk condition bounds the actual chord scale by one and preserves its nonnegative orientation. -/
private theorem scale_bounds (point : Point Rational)
    (disk : point.x * point.x + point.y * point.y ≤ 1) (gap : 0 < 1 - point.x) :
    0 ≤ scale point ∧ scale point ≤ 1 := by
  have displacement := displacement_positive point gap
  have denominator := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) gap
  constructor
  · exact (Fraction.Order.Field.div_pos_direct displacement denominator).le
  · apply (Fraction.Order.Field.div_le_iff_pos denominator).mpr
    have shifted := Arithmetic.add_le_add_right_direct disk (1 - 2 * point.x)
    calc
      displacementSquared point = point.x * point.x + point.y * point.y + (1 - 2 * point.x) := by
        dsimp only [displacementSquared]; ring1
      _ ≤ 1 + (1 - 2 * point.x) := shifted
      _ = 1 * (2 * (1 - point.x)) := by ring1

/-- Actual quadrant rotation commutes with the original affine combination. -/
private theorem rotate_affine (index : Quadrant) (first second : Point Rational) (left right : Rational) :
    Affine.affineCombination left (Quadrant.rotate index first) right (Quadrant.rotate index second) =
      Quadrant.rotate index (Affine.affineCombination left first right second) := by
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Affine.affineCombination, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three] <;> apply Point.ext <;> ring1

/-- The same actual chord map stays in the original curved cap on its entire retained unit square. -/
theorem parameterize_contains (boundaries : Boundaries) (index : Quadrant) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    Contains index (parameterize boundaries index scale time) := by
  let point := Quadrant.unrotate index (boundaries.point index 1 time)
  let mixture : Point Rational := ⟨1 - scale + scale * point.x, scale * point.y⟩
  have actual : parameterize boundaries index scale time = Quadrant.rotate index mixture := by
    dsimp only [parameterize]
    have original := (Quadrant.rotate_unrotate index (boundaries.point index 1 time)).symm
    rewrite [original]
    change Affine.affineCombination (1 - scale) (Quadrant.rotate index ⟨1, 0⟩)
      scale (Quadrant.rotate index point) = _
    rewrite [rotate_affine]
    apply congrArg (Quadrant.rotate index)
    apply Point.ext <;> dsimp only [mixture, Affine.affineCombination] <;> ring1
  have quadrant := (boundaries.arc_contains index time timeLower timeUpper).2
  have radius : point.x * point.x + point.y * point.y = 1 := by
    dsimp only [point]
    rewrite [Quadrant.unrotate_radius]
    have original := boundaries.arc_radius index time
    rewrite [radiusSquared_eval] at original
    exact original
  have first := Arithmetic.sq_nonneg_direct (1 - point.x)
  have second := Arithmetic.sq_nonneg_direct point.y
  rewrite [pow_two] at first second
  have displacementNonnegative : 0 ≤ displacementSquared point := by
    have sum := Arithmetic.add_le_add_direct first second
    have zero : (0 : Rational) + 0 = 0 := by ring1
    rewrite [zero] at sum
    exact sum
  have complement := Arithmetic.sub_nonneg_direct scaleUpper
  have product := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct scaleLower complement)
    displacementNonnegative
  have disk : mixture.x * mixture.x + mixture.y * mixture.y ≤ 1 := by
    have reading : mixture.x * mixture.x + mixture.y * mixture.y =
        1 - scale * (1 - scale) * displacementSquared point := by
      calc
        _ = 1 - scale * (1 - scale) * displacementSquared point +
            scale * (point.x * point.x + point.y * point.y - 1) := by
          dsimp only [mixture, displacementSquared]; ring1
        _ = _ := by rewrite [radius]; ring1
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct product) 1
    rewrite [reading]
    calc
      _ = -(scale * (1 - scale) * displacementSquared point) + 1 := by ring1
      _ ≤ -(0 : Rational) + 1 := translated
      _ = 1 := by ring1
  have signs : 0 ≤ mixture.x ∧ 0 ≤ mixture.y := by
    constructor
    · have sum := Arithmetic.add_le_add_direct complement (Arithmetic.mul_nonneg_direct scaleLower quadrant.1)
      have zero : (0 : Rational) + 0 = 0 := by ring1
      rewrite [zero] at sum
      exact sum
    · exact Arithmetic.mul_nonneg_direct scaleLower quadrant.2
  have pointBounds := coordinate_upper point radius.le
  have firstSquare := Arithmetic.mul_le_mul_of_nonneg_right_direct pointBounds.1 quadrant.1
  have secondSquare := Arithmetic.mul_le_mul_of_nonneg_right_direct pointBounds.2 quadrant.2
  have sum := Arithmetic.add_le_add_direct firstSquare secondSquare
  rewrite [Fraction.Field.one_mul, Fraction.Field.one_mul, radius] at sum
  have excess := Arithmetic.mul_nonneg_direct scaleLower (Arithmetic.sub_nonneg_direct sum)
  have cap : 1 ≤ mixture.x + mixture.y := by
    have translated := Arithmetic.add_le_add_right_direct excess 1
    calc
      1 = (0 : Rational) + 1 := by ring1
      _ ≤ scale * (point.x + point.y - 1) + 1 := translated
      _ = _ := by dsimp only [mixture]; ring1
  rewrite [actual]
  refine ⟨⟨?_, (Quadrant.contains_rotate index mixture).mpr signs⟩, ?_⟩
  · change radiusSquared.eval (Point.environment (Quadrant.rotate index mixture)) ≤ 1
    rewrite [radiusSquared_eval, Quadrant.rotate_radius]
    exact disk
  · rewrite [Quadrant.unrotate_rotate]
    exact cap

/-- Inverse rotation reads the same original chord point through its original stored arc coordinates. -/
theorem unrotate_parameterize (boundaries : Boundaries) (index : Quadrant) (chord time : Rational) :
    Quadrant.unrotate index (parameterize boundaries index chord time) =
      ⟨1 - chord + chord * (Quadrant.unrotate index (boundaries.point index 1 time)).x,
        chord * (Quadrant.unrotate index (boundaries.point index 1 time)).y⟩ := by
  rewrite [parameterize_readback, boundaries.arc_coordinates, Quadrant.unrotate_rotate, Quadrant.unrotate_rotate]
  apply Point.ext <;> simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The original chord displacement and original axis gap determine the actual supplied chord scale. -/
theorem parameterize_displacement (boundaries : Boundaries) (index : Quadrant) (chord time : Rational) :
    displacementSquared (Quadrant.unrotate index (parameterize boundaries index chord time)) =
      2 * chord * (1 - (Quadrant.unrotate index (parameterize boundaries index chord time)).x) := by
  let arc := Quadrant.unrotate index (boundaries.point index 1 time)
  have unit : arc.x * arc.x + arc.y * arc.y = 1 := by
    dsimp only [arc]
    rewrite [Quadrant.unrotate_radius]
    have original := boundaries.arc_radius index time
    rewrite [radiusSquared_eval] at original
    exact original
  rewrite [unrotate_parameterize]
  change displacementSquared (⟨1 - chord + chord * arc.x, chord * arc.y⟩ : Point Rational) = _
  calc
    _ = chord * chord * (arc.x * arc.x + arc.y * arc.y - 1) +
        2 * chord * (1 - (1 - chord + chord * arc.x)) := by dsimp only [displacementSquared]; ring1
    _ = _ := by rewrite [unit]; ring1

/-- Clearing the original circle denominator gives the actual chord point's axis gap. -/
theorem parameterize_gap (boundaries : Boundaries) (index : Quadrant) (chord time : Rational) :
    (1 - (Quadrant.unrotate index (parameterize boundaries index chord time)).x) * (time ^ 2 + 1) =
      2 * chord * time ^ 2 := by
  have denominator := Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct time)
    (by decide : (0 : Rational) < 1)
  have quotient := Fraction.Field.div_mul_cancel_of_ne (chord * (1 - time ^ 2)) (time ^ 2 + 1) denominator.ne'
  rewrite [parameterize_readback, Quadrant.unrotate_rotate]
  change (1 - (1 - chord + (chord * (1 - time ^ 2)) / (time ^ 2 + 1))) * (time ^ 2 + 1) = _
  calc
    _ = chord * (time ^ 2 + 1) - ((chord * (1 - time ^ 2)) / (time ^ 2 + 1)) *
        (time ^ 2 + 1) := by ring1
    _ = _ := by rewrite [quotient]; ring1

/-- A nonzero scale and nonzero original arc parameter keep the actual chord point away from its collapsed axis. -/
theorem parameterize_gap_ne_zero (boundaries : Boundaries) (index : Quadrant) (chord time : Rational)
    (chordNonzero : chord ≠ 0) (timeNonzero : time ≠ 0) :
    1 - (Quadrant.unrotate index (parameterize boundaries index chord time)).x ≠ 0 := by
  have product := parameterize_gap boundaries index chord time
  have nonzero := Fraction.Field.mul_ne_zero_direct
    (Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) chordNonzero)
    (Fraction.Field.mul_ne_zero_direct timeNonzero timeNonzero)
  intro zero
  rewrite [zero, Fraction.Field.zero_mul_direct, pow_two] at product
  exact nonzero product.symm

/-- The actual inverse chord scale reads back every original noncollapsed chord point. -/
theorem scale_parameterize (boundaries : Boundaries) (index : Quadrant) (chord time : Rational)
    (gap : 1 - (Quadrant.unrotate index (parameterize boundaries index chord time)).x ≠ 0) :
    scale (Quadrant.unrotate index (parameterize boundaries index chord time)) = chord := by
  have denominator := Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) gap
  apply Fraction.Field.mul_right_cancel_of_ne denominator
  dsimp only [scale]
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominator, parameterize_displacement]
  ring1

/-- Equal original noncollapsed chord points have the same supplied scale and original arc parameter.

The actual displacement law determines both chord scales from the same
axis gap. Cancelling that nonzero scale recovers the same original arc
point, and the original unit-circle inverse recovers its parameter.
-/
theorem parameterize_injective (boundaries : Boundaries) (index : Quadrant)
    (leftScale leftTime rightScale rightTime : Rational) (leftNonzero : leftScale ≠ 0)
    (gap : 1 - (Quadrant.unrotate index (parameterize boundaries index leftScale leftTime)).x ≠ 0)
    (same : parameterize boundaries index leftScale leftTime = parameterize boundaries index rightScale rightTime) :
    leftScale = rightScale ∧ leftTime = rightTime := by
  have rightGap : 1 - (Quadrant.unrotate index (parameterize boundaries index rightScale rightTime)).x ≠ 0 := by
    rewrite [← same]
    exact gap
  have scaleEquality : leftScale = rightScale := by
    calc
      _ = scale (Quadrant.unrotate index (parameterize boundaries index leftScale leftTime)) :=
        (scale_parameterize boundaries index leftScale leftTime gap).symm
      _ = scale (Quadrant.unrotate index (parameterize boundaries index rightScale rightTime)) :=
        congrArg (fun point => scale (Quadrant.unrotate index point)) same
      _ = _ := scale_parameterize boundaries index rightScale rightTime rightGap
  refine ⟨scaleEquality, ?_⟩
  cases scaleEquality
  have coordinates := congrArg (Quadrant.unrotate index) same
  rewrite [unrotate_parameterize, unrotate_parameterize] at coordinates
  have arcEquality : Quadrant.unrotate index (boundaries.point index 1 leftTime) =
      Quadrant.unrotate index (boundaries.point index 1 rightTime) := by
    apply Point.ext
    · have first := congrArg Point.x coordinates
      change 1 - leftScale + leftScale * _ = 1 - leftScale + leftScale * _ at first
      apply Fraction.Field.mul_right_cancel_of_ne leftNonzero
      calc
        _ = (1 - leftScale + leftScale *
            (Quadrant.unrotate index (boundaries.point index 1 leftTime)).x) - (1 - leftScale) := by ring1
        _ = _ := by rewrite [first]; ring1
    · have second := congrArg Point.y coordinates
      change leftScale * _ = leftScale * _ at second
      apply Fraction.Field.mul_right_cancel_of_ne leftNonzero
      calc
        _ = leftScale * (Quadrant.unrotate index (boundaries.point index 1 leftTime)).y := by ring1
        _ = _ := by rewrite [second]; ring1
  let inverse (point : Point Rational) : Rational := point.y / (1 + point.x)
  have circleReadback (time : Rational) :
      Quadrant.unrotate index (boundaries.point index 1 time) =
        (⟨((Circle.circle 1).point time).re, ((Circle.circle 1).point time).im⟩ : Point Rational) :=
    (congrArg (Quadrant.unrotate index) (boundaries.arc_rotate index time)).trans
      (Quadrant.unrotate_rotate index _)
  have parameterReadback (time : Rational) :
      inverse (Quadrant.unrotate index (boundaries.point index 1 time)) = time :=
    (congrArg inverse (circleReadback time)).trans (Circle.circle_one_parameter_of_point time)
  exact (parameterReadback leftTime).symm.trans
    ((congrArg inverse arcEquality).trans (parameterReadback rightTime))

/-- Exactly the two original collapsed parameter sides map to the fixed original unit axis. -/
theorem parameterize_axis (boundaries : Boundaries) (index : Quadrant) (chord time : Rational) :
    parameterize boundaries index chord time = Quadrant.axis index ↔ chord = 0 ∨ time = 0 := by
  constructor
  · intro same
    by_cases chordZero : chord = 0
    · exact Or.inl chordZero
    · by_cases timeZero : time = 0
      · exact Or.inr timeZero
      · have gap := parameterize_gap_ne_zero boundaries index chord time chordZero timeZero
        apply False.elim
        apply gap
        rewrite [same]
        change 1 - (Quadrant.unrotate index (Quadrant.rotate index (⟨1, 0⟩ : Point Rational))).x = 0
        rewrite [Quadrant.unrotate_rotate]
        ring1
  · intro collapsed
    rcases collapsed with chordZero | timeZero
    · rewrite [chordZero]
      exact parameterize_zero boundaries index time
    · rewrite [timeZero]
      exact parameterize_initial boundaries index chord

/-- Compute the original cap's actual rational chord and circle parameters from its original point. -/
@[expose] def coordinates (index : Quadrant) (original : Point Rational) : Point Rational :=
  let point := Quadrant.unrotate index original
  if point.x = 1 then ⟨0, 0⟩
  else ⟨scale point, Boundaries.arcParameter index (Quadrant.rotate index (exit point))⟩

/-- Every actual original cap point has an explicit rational preimage in its same stored chord map.

The fixed original axis is handled directly. Every other original point
has positive original axis displacement, a rational unit-circle exit in
the same quadrant, and a bounded rational chord scale. The same supplied
boundary bank supplies the circle preimage and retains its coefficients.
-/
theorem covers (boundaries : Boundaries) (index : Quadrant) (original : Point Rational)
    (inside : Contains index original) :
    0 ≤ (coordinates index original).x ∧ (coordinates index original).x ≤ 1 ∧
      0 ≤ (coordinates index original).y ∧ (coordinates index original).y ≤ 1 ∧
      parameterize boundaries index (coordinates index original).x (coordinates index original).y = original := by
  let point := Quadrant.unrotate index original
  have disk : point.x * point.x + point.y * point.y ≤ 1 := by
    dsimp only [point]
    rewrite [Quadrant.unrotate_radius]
    have actual := inside.1.1
    rewrite [InDisk, radiusSquared_eval] at actual
    exact actual
  by_cases first : point.x = 1
  · have actual := axis_of_first point disk first
    have same : original = Quadrant.axis index := by
      have rotated := congrArg (Quadrant.rotate index) actual
      dsimp only [point] at rotated
      rewrite [Quadrant.rotate_unrotate] at rotated
      exact rotated
    dsimp only [coordinates]
    change 0 ≤ (if point.x = 1 then (⟨0, 0⟩ : Point Rational) else _).x ∧ _
    rewrite [ite_eq_left first]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    exact (parameterize_zero boundaries index 0).trans same.symm
  · have upper := (coordinate_upper point disk).1
    have strict : point.x < 1 := ⟨upper, fun reverse => first (Fraction.Order.Basic.le_antisymm _ _ upper reverse)⟩
    have gap := Arithmetic.sub_pos_direct strict
    have displacement := displacement_positive point gap
    have nonnegative := exit_nonnegative point inside.1.2.2 inside.2 gap
    have radius : radiusSquared.eval (Point.environment (Quadrant.rotate index (exit point))) = 1 := by
      rewrite [radiusSquared_eval, Quadrant.rotate_radius]
      exact exit_unit point displacement.ne'
    have quadrant : Quadrant.Contains index (Quadrant.rotate index (exit point)) :=
      (Quadrant.contains_rotate index _).mpr nonnegative
    have arc := boundaries.arc_covers index _ radius quadrant
    have bounds := scale_bounds point disk gap
    dsimp only [coordinates]
    change 0 ≤ (if point.x = 1 then (⟨0, 0⟩ : Point Rational) else _).x ∧ _
    rewrite [ite_eq_right first]
    refine ⟨bounds.1, bounds.2, arc.1, arc.2.1, ?_⟩
    dsimp only [parameterize]
    rewrite [arc.2.2]
    change Affine.affineCombination (1 - scale point) (Quadrant.rotate index ⟨1, 0⟩)
      (scale point) (Quadrant.rotate index (exit point)) = original
    rewrite [rotate_affine, recover point displacement.ne' gap.ne']
    exact Quadrant.rotate_unrotate index original

/-- The actual inverse coordinates read back both supplied positive noncollapsed unit-square parameters.

The original cap coverage constructor supplies a bounded preimage of the
same original chord point. The genuine noncollapsed injectivity law
identifies that computed preimage with the original supplied parameters.
The collapsed scale-zero and time-zero sides are excluded explicitly.
-/
theorem coordinates_parameterize (boundaries : Boundaries) (index : Quadrant) (chord time : Rational)
    (chordPositive : 0 < chord) (chordUpper : chord ≤ 1) (timePositive : 0 < time) (timeUpper : time ≤ 1) :
    coordinates index (parameterize boundaries index chord time) = (⟨chord, time⟩ : Point Rational) := by
  have inside := parameterize_contains boundaries index chord time chordPositive.le chordUpper timePositive.le timeUpper
  have original := covers boundaries index _ inside
  have unique := parameterize_injective boundaries index chord time
    (coordinates index (parameterize boundaries index chord time)).x
    (coordinates index (parameterize boundaries index chord time)).y chordPositive.ne'
    (parameterize_gap_ne_zero boundaries index chord time chordPositive.ne' timePositive.ne') original.2.2.2.2.symm
  exact Point.ext unique.1.symm unique.2.symm

/-- Existing rational point data certified as bounded parameters for the same original cap point and boundary bank. -/
abbrev Parameters (boundaries : Boundaries) (index : Quadrant) (original : Point Rational) :=
  { parameters : Point Rational // Contains index original ∧
      0 ≤ parameters.x ∧ parameters.x ≤ 1 ∧ 0 ≤ parameters.y ∧ parameters.y ≤ 1 ∧
        parameterize boundaries index parameters.x parameters.y = original }

namespace Parameters

/-- Compute and retain the actual rational inverse coordinates with their original region and boundary-bank indices. -/
@[expose] def ofPoint (boundaries : Boundaries) (index : Quadrant) (original : Point Rational)
    (inside : Contains index original) : Parameters boundaries index original :=
  let parameters := coordinates index original
  ⟨parameters, inside, covers boundaries index original inside⟩

/-- The stored original inverse parameters are exactly the original rational coordinate computation. -/
theorem ofPoint_coordinates (boundaries : Boundaries) (index : Quadrant) (original : Point Rational)
    (inside : Contains index original) :
    (ofPoint boundaries index original inside).val = coordinates index original := rfl

end Parameters

/-- A strict chord contraction with positive original arc time lies in the genuine open disk sector.

The original unit arc and its positive transverse coordinate give a positive
chord displacement. Its actual convex contraction has strictly smaller disk
radius, including the terminal arc time shared with the triangle chord.
-/
theorem strict_contains (boundaries : Boundaries) (index : Quadrant) (scale time : Rational)
    (scalePositive : 0 < scale) (scaleUpper : scale < 1) (timePositive : 0 < time) (timeUpper : time ≤ 1) :
    Sector.StrictContains index (parameterize boundaries index scale time) := by
  let arc := Quadrant.unrotate index (boundaries.point index 1 time)
  let mixture : Point Rational := ⟨1 - scale + scale * arc.x, scale * arc.y⟩
  have arcRadius : arc.x * arc.x + arc.y * arc.y = 1 := by
    dsimp only [arc]
    rewrite [Quadrant.unrotate_radius]
    exact (radiusSquared_eval _).symm.trans (boundaries.arc_radius index time)
  have arcFirst : 0 ≤ arc.x := (boundaries.arc_contains index time timePositive.le timeUpper).2.1
  have arcLast : 0 < arc.y := by
    dsimp only [arc]
    rewrite [boundaries.arc_coordinates, Quadrant.unrotate_rotate]
    exact Fraction.Order.Field.div_pos_direct
      (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) timePositive)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct time) (by decide))
  have displacementPositive : 0 < displacementSquared arc :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      ((Arithmetic.sq_nonneg_direct (1 - arc.x)).trans_eq (by ring1))
      (Arithmetic.mul_pos_direct arcLast arcLast)
  have complement := Arithmetic.sub_pos_direct scaleUpper
  have errorPositive := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct scalePositive complement)
    displacementPositive
  have identity : mixture.x * mixture.x + mixture.y * mixture.y =
      1 - scale * (1 - scale) * displacementSquared arc := by
    calc
      _ = 1 - scale * (1 - scale) * displacementSquared arc +
          scale * (arc.x * arc.x + arc.y * arc.y - 1) := by
        dsimp only [mixture, displacementSquared]
        ring1
      _ = _ := by rewrite [arcRadius]; ring1
  have radiusReading : radiusSquared.eval (Point.environment (parameterize boundaries index scale time)) =
      mixture.x * mixture.x + mixture.y * mixture.y :=
    (radiusSquared_eval _).trans ((Quadrant.unrotate_radius index _).symm.trans
      (congrArg (fun point : Point Rational => point.x * point.x + point.y * point.y)
        (unrotate_parameterize boundaries index scale time)))
  refine ⟨?_, ?_, ?_⟩
  · exact (radiusReading.trans identity).trans_lt
      ((Arithmetic.sub_lt_sub_left_direct errorPositive 1).trans_eq (by ring1))
  · rewrite [unrotate_parameterize]
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct complement
      (Arithmetic.mul_nonneg_direct scalePositive.le arcFirst)
  · rewrite [unrotate_parameterize]
    exact Arithmetic.mul_pos_direct scalePositive arcLast

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap
