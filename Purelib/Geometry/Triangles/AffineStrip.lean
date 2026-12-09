module

public import Purelib.Geometry.Triangles.ClippedTriangle
public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Exact triangular strips with one unchanged projected coordinate -/

namespace Purelib.Geometry.Triangles.AffineStrip

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Plane.Point.Affine (affineCombination affineCombinationThree)
open Purelib.Geometry.Triangles.ClippedTriangle (Axis cutCoordinate toCanonical toPoint)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Shift the displayed planar point perpendicular to its unchanged coordinate. -/
@[expose] public def shift (fixed : Axis) (point : Point Rational) (offset : Rational) : Point Rational :=
  match fixed with
  | .x => ⟨point.x, point.y + offset⟩
  | .y => ⟨point.x + offset, point.y⟩

/-- One displayed strip point at its unchanged affine clock and signed perpendicular offset. -/
@[expose] public def point (fixed : Axis) (start finish : Point Rational) (clock offset : Rational) : Point Rational :=
  shift fixed (affineCombination (1 - clock) start clock finish) offset

/-- The first oriented triangle of the band occupies the lower-offset side of the diagonal. -/
@[expose] public def firstFace (fixed : Axis) (start finish : Point Rational)
    (radius : Rational) : CoordinateTriangle :=
  ⟨toCanonical (shift fixed start (-radius)), toCanonical (shift fixed finish (-radius)),
    toCanonical (shift fixed finish radius)⟩

/-- The second oriented triangle occupies the upper-offset side of the same diagonal. -/
@[expose] public def lastFace (fixed : Axis) (start finish : Point Rational)
    (radius : Rational) : CoordinateTriangle :=
  ⟨toCanonical (shift fixed start (-radius)), toCanonical (shift fixed finish radius),
    toCanonical (shift fixed start radius)⟩

/-- The exact unchanged span between the two displayed endpoints. -/
@[expose] public def span (fixed : Axis) (start finish : Point Rational) : Rational :=
  Fraction.abs (cutCoordinate fixed finish - cutCoordinate fixed start)

/-- The oriented cap bounded by two displayed chords and their two actual end connectors. -/
@[expose] public def capBetween (start finish movedStart movedFinish : Point Rational) : Rational :=
  coordinateTriangleArea (toCanonical start) (toCanonical finish) (toCanonical movedFinish) +
    coordinateTriangleArea (toCanonical start) (toCanonical movedFinish) (toCanonical movedStart)

/-- Read the cap whose endpoints move only perpendicular to their unchanged coordinate. -/
public def cap (fixed : Axis) (start finish : Point Rational) (initial terminal : Rational) : Rational :=
  capBetween start finish (shift fixed start initial) (shift fixed finish terminal)

/-- The displacement cap uses the actual shifted endpoints and their original connectors. -/
public theorem cap_eq_between (fixed : Axis) (start finish : Point Rational) (initial terminal : Rational) :
    cap fixed start finish initial terminal =
      capBetween start finish (shift fixed start initial) (shift fixed finish terminal) := (rfl)

/-- A subinterval of the original affine chord pays precisely its share of the unchanged span. -/
public theorem span_subsegment (fixed : Axis) (start finish : Point Rational) (first last : Rational) :
    span fixed (affineCombination (1 - first) start first finish)
      (affineCombination (1 - last) start last finish) =
        Fraction.abs (last - first) * span fixed start finish := by
  have affineSpan (a b : Rational) :
      (1 - last) * a + last * b - ((1 - first) * a + first * b) = (last - first) * (b - a) := by ring1
  cases fixed with
  | x =>
    change Fraction.abs ((1 - last) * start.x + last * finish.x -
      ((1 - first) * start.x + first * finish.x)) = Fraction.abs (last - first) * Fraction.abs (finish.x - start.x)
    rw [affineSpan, abs_mul_direct]
  | y =>
    change Fraction.abs ((1 - last) * start.y + last * finish.y -
      ((1 - first) * start.y + first * finish.y)) = Fraction.abs (last - first) * Fraction.abs (finish.y - start.y)
    rw [affineSpan, abs_mul_direct]

/-- The signed cap uses the average of the two actual signed perpendicular offsets. -/
public theorem abs_cap_eq (fixed : Axis) (start finish : Point Rational) (initial terminal : Rational) :
    Fraction.abs (cap fixed start finish initial terminal) =
      span fixed start finish * Fraction.abs (initial + terminal) * (1 / 2) := by
  have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  unfold span cap capBetween
  cases fixed
  · rw [show coordinateTriangleArea (toCanonical start) (toCanonical finish)
        (toCanonical (shift .x finish terminal)) +
      coordinateTriangleArea (toCanonical start) (toCanonical (shift .x finish terminal))
        (toCanonical (shift .x start initial)) = ((finish.x - start.x) * (initial + terminal)) * (1 / 2) by
      dsimp only [coordinateTriangleArea, toCanonical, shift]
      simp only [Fraction.Field.div_eq_mul_inv_direct, one_mul]
      ring1, abs_mul_direct, abs_mul_direct, abs_of_nonnegative half]
    rfl
  · rw [show coordinateTriangleArea (toCanonical start) (toCanonical finish)
        (toCanonical (shift .y finish terminal)) +
      coordinateTriangleArea (toCanonical start) (toCanonical (shift .y finish terminal))
        (toCanonical (shift .y start initial)) = -(((finish.y - start.y) * (initial + terminal)) * (1 / 2)) by
      dsimp only [coordinateTriangleArea, toCanonical, shift]
      simp only [Fraction.Field.div_eq_mul_inv_direct, one_mul]
      ring1, abs_neg_direct, abs_mul_direct, abs_mul_direct, abs_of_nonnegative half]
    rfl

/-- The actual chord cap is paid by the envelope radius times its unchanged span. -/
public theorem abs_cap_le (fixed : Axis) (start finish : Point Rational) {initial terminal radius : Rational}
    (initialPaid : Fraction.abs initial ≤ radius) (terminalPaid : Fraction.abs terminal ≤ radius) :
    Fraction.abs (cap fixed start finish initial terminal) ≤ radius * span fixed start finish := by
  rw [abs_cap_eq]
  have spanNonnegative : 0 ≤ span fixed start finish := Arithmetic.abs_nonneg_direct _
  have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have paid := (abs_add_le_direct initial terminal).trans (Arithmetic.add_le_add_direct initialPaid terminalPaid)
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct paid spanNonnegative) half).trans_eq (by
      simp only [Fraction.Field.div_eq_mul_inv_direct, one_mul]
      calc
        _ = ((2 : Rational) * (2 : Rational)⁻¹) * (radius * span fixed start finish) := by ring1
        _ = _ := by rw [Fraction.Field.mul_inv_cancel _ (by decide +kernel), one_mul])

/-- Two successive perpendicular offsets add in the same original coordinate. -/
private theorem shift_add (fixed : Axis) (point : Point Rational) (first last : Rational) :
    shift fixed (shift fixed point first) last = shift fixed point (first + last) := by
  cases fixed <;> apply Point.ext <;> dsimp only [shift] <;> ring1

/-- Offsetting the two endpoints preserves their actual unchanged coordinate span. -/
public theorem span_shift (fixed : Axis) (start finish : Point Rational) (initial terminal : Rational) :
    span fixed (shift fixed start initial) (shift fixed finish terminal) = span fixed start finish := by
  cases fixed <;> rfl

/-- The two original envelope triangle occurrences in their directed order. -/
@[expose] public def faces (fixed : Axis) (start finish : Point Rational) (radius : Rational) :
    List CoordinateTriangle :=
  [firstFace fixed start finish radius, lastFace fixed start finish radius]

/-- The signed two-triangle sum of the displayed strip, taken in magnitude. -/
@[expose] public def area (fixed : Axis) (start finish : Point Rational) (radius : Rational) : Rational :=
  Fraction.abs (CoordinateFan.areaSum (faces fixed start finish radius))

/-- Both original envelope triangles together have width times their actual unchanged span. -/
public theorem area_eq (fixed : Axis) (start finish : Point Rational) {radius : Rational}
    (nonnegative : 0 ≤ radius) : area fixed start finish radius = 2 * radius * span fixed start finish := by
  have width : 0 ≤ 2 * radius := Arithmetic.mul_nonneg_direct (by decide +kernel) nonnegative
  have original : -radius + 2 * radius = radius := by ring1
  have exactCap : area fixed start finish radius =
      Fraction.abs (cap fixed (shift fixed start (-radius)) (shift fixed finish (-radius))
        (2 * radius) (2 * radius)) := by
    unfold area cap capBetween
    rw [shift_add, shift_add, original]
    change Fraction.abs (_ + (_ + 0)) = Fraction.abs (_ + _)
    rw [add_zero]
    rfl
  rw [exactCap, abs_cap_eq, span_shift, abs_of_nonnegative
    (show 0 ≤ 2 * radius + 2 * radius from
      (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct width width))]
  simp only [Fraction.Field.div_eq_mul_inv_direct, one_mul]
  calc
    _ = ((2 : Rational) * (2 : Rational)⁻¹) * (2 * radius * span fixed start finish) := by ring1
    _ = _ := by rw [Fraction.Field.mul_inv_cancel _ (by decide +kernel), one_mul]

/-- A band retains two original ordered triangle slots. -/
@[expose] public def face (fixed : Axis) (start finish : Point Rational) (radius : Rational)
    (index : Fin 2) : CoordinateTriangle :=
  if index.val = 0 then firstFace fixed start finish radius else lastFace fixed start finish radius

/-- Normalize the original perpendicular offset within the closed strip, including zero width. -/
private def transverseClock {offset radius : Rational} (paid : Fraction.abs offset ≤ radius) :
    {u : Rational // 0 ≤ u ∧ u ≤ 1 ∧ offset = -radius + 2 * radius * u} := by
  have upper : offset ≤ radius := (Basic.le_max_left _ _).trans paid
  have lower := Arithmetic.neg_le_neg_direct ((Basic.le_max_right offset (-offset)).trans paid)
  rw [neg_neg] at lower
  have nonnegative := (Arithmetic.abs_nonneg_direct offset).trans paid
  if collapse : radius = 0 then
    have zero : offset = 0 := Basic.le_antisymm _ _
      (upper.trans_eq collapse) (by rw [collapse, neg_zero] at lower; exact lower)
    exact ⟨0, le_rfl, by decide +kernel, by rw [collapse, zero]; ring1⟩
  else
    have radiusPositive : 0 < radius := ⟨nonnegative, fun upper => collapse (Basic.le_antisymm _ _ upper nonnegative)⟩
    have positive : 0 < 2 * radius := Arithmetic.mul_pos_direct (by decide +kernel) radiusPositive
    let u := (offset + radius) / (2 * radius)
    have shift : (offset + radius) = (2 * radius) * u :=
      ((show (2 * radius) * u = u * (2 * radius) by ring1).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')).symm
    refine ⟨u, Field.div_nonneg_direct ?_ positive.le, (Field.div_le_iff_pos positive).mpr ?_, ?_⟩
    · exact (show (0 : Rational) = -radius + radius by ring1).trans_le
        (Arithmetic.add_le_add_direct lower le_rfl)
    · exact (Arithmetic.add_le_add_direct upper le_rfl).trans_eq (by ring1)
    · calc
        _ = -radius + (offset + radius) := by ring1
        _ = _ := by rw [shift]

/-- Locate a point on the strip in one of its two actual triangle occurrences.

The original longitudinal clock stays unchanged. The selected triangle
uses explicit nonnegative barycentric weights, including when the two
projected endpoints have equal unchanged coordinate or the width is zero.
-/
public def locate (fixed : Axis) (start finish : Point Rational)
    {clock offset radius : Rational} (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (paid : Fraction.abs offset ≤ radius) :
    {index : Fin 2 // let observed := face fixed start finish radius index
      LiesOnTriangle (point fixed start finish clock offset)
        (toPoint observed.first) (toPoint observed.second) (toPoint observed.third)} := by
  let transverse := transverseClock paid
  let u := transverse.val
  have offsetRead : offset = -radius + 2 * radius * u := transverse.property.2.2
  if alongLower : u ≤ clock then
    refine ⟨0, ?_⟩
    change LiesOnTriangle _ (shift fixed start (-radius)) (shift fixed finish (-radius)) (shift fixed finish radius)
    refine LiesOnTriangle.ofWeights _ _ _ _ (1 - clock) (clock - u) u
      (Arithmetic.sub_nonneg_direct upper) (Arithmetic.sub_nonneg_direct alongLower)
      transverse.property.1 (by ring1) ?_
    rw [offsetRead]
    cases fixed <;> apply Point.ext <;> dsimp only [affineCombinationThree, affineCombination, point, shift] <;> ring1
  else
    refine ⟨1, ?_⟩
    change LiesOnTriangle _ (shift fixed start (-radius)) (shift fixed finish radius) (shift fixed start radius)
    refine LiesOnTriangle.ofWeights _ _ _ _ (1 - u) clock (u - clock)
      (Arithmetic.sub_nonneg_direct transverse.property.2.1) lower
      (Arithmetic.sub_nonneg_direct ((Arithmetic.lt_of_not_ge_direct alongLower).le)) (by ring1) ?_
    rw [offsetRead]
    cases fixed <;> apply Point.ext <;> dsimp only [affineCombinationThree, affineCombination, point, shift] <;> ring1

end Purelib.Geometry.Triangles.AffineStrip
