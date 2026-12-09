module

public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Geometry
public import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox.Taylor
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

/-! # Lower energy of oriented rational triangles at a finite auxiliary depth -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea coordinateTriangleArea_cyclic)
open Purelib.Integration.Energy
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)

set_option genInjectivity false in
/-- One directed triangle edge whose start vertex lies in `box` and whose squared length is at most `span ^ 2`. -/
public structure DirectedEdgeSpan (box : Box) (start finish : Canonical) (span : Rational) : Prop where
  /-- The starting vertex belongs to the containing support. -/
  inside : box.Contains start
  /-- The directed edge has squared length at most `span ^ 2`. -/
  bound : normSq (finish - start) ≤ span ^ 2

set_option genInjectivity false in
/-- The original oriented triangle and its three length bounds in one containing support. -/
public structure OrientedTriangleSpan (box : Box) (first second third : Canonical) (span : Rational) : Prop where
  /-- First vertex containment and first directed edge bound. -/
  firstEdge : DirectedEdgeSpan box first second span
  /-- Second vertex containment and second directed edge bound. -/
  secondEdge : DirectedEdgeSpan box second third span
  /-- Third vertex containment and closing directed edge bound. -/
  thirdEdge : DirectedEdgeSpan box third first span
  /-- The original order has nonnegative signed coordinate area. -/
  oriented : 0 ≤ coordinateTriangleArea first second third

namespace OrientedTriangleSpan

variable {box : Box} {first second third : Canonical} {span : Rational}

/-- The first original coordinate belongs to the same support. -/
public theorem firstInside (held : OrientedTriangleSpan box first second third span) : box.Contains first :=
  held.firstEdge.inside

/-- The second original coordinate belongs to the same support. -/
public theorem secondInside (held : OrientedTriangleSpan box first second third span) : box.Contains second :=
  held.secondEdge.inside

/-- The third original coordinate belongs to the same support. -/
public theorem thirdInside (held : OrientedTriangleSpan box first second third span) : box.Contains third :=
  held.thirdEdge.inside

/-- The first directed edge has the displayed squared length bound. -/
public theorem firstSpan (held : OrientedTriangleSpan box first second third span) :
    normSq (second - first) ≤ span ^ 2 :=
  held.firstEdge.bound

/-- The middle directed edge has the displayed squared length bound. -/
public theorem secondSpan (held : OrientedTriangleSpan box first second third span) :
    normSq (third - second) ≤ span ^ 2 :=
  held.secondEdge.bound

/-- The closing directed edge has the displayed squared length bound. -/
public theorem thirdSpan (held : OrientedTriangleSpan box first second third span) :
    normSq (first - third) ≤ span ^ 2 :=
  held.thirdEdge.bound

/-- Cycle the same oriented triangle and the original three side bounds. -/
private theorem rotate (held : OrientedTriangleSpan box first second third span) :
    OrientedTriangleSpan box second third first span :=
  ⟨held.secondEdge, held.thirdEdge, held.firstEdge,
    held.oriented.trans_eq (coordinateTriangleArea_cyclic first second third).symm⟩

/-- The original support contains the midpoint of each of its own segments. -/
private theorem midpoint_inside {first last : Canonical} (left : box.Contains first) (right : box.Contains last) :
    box.Contains (segmentMidpoint first last) :=
  Box.contains_line left right (by decide)

/-- A quarter of the old squared span is the square of the new half span. -/
private theorem half_square (span : Rational) : (1 / 4 : Rational) * span ^ 2 = (span * (1 / 2)) ^ 2 := by
  have quarter : (1 / 4 : Rational) = (1 / 2) ^ 2 := by decide
  rw [quarter]
  ring1

/-- A quarter of one old quadrance is paid by the corresponding new half span. -/
private theorem half_span {old new : Rational} (same : new = (1 / 4 : Rational) * old)
    (bound : old ≤ span ^ 2) : new ≤ (span * (1 / 2)) ^ 2 :=
  same.trans_le ((Arithmetic.mul_le_mul_of_nonneg_left_direct bound (by decide)).trans_eq
    (half_square span))

/-- The first original corner and its two midpoints have the half span. -/
private theorem corner (held : OrientedTriangleSpan box first second third span) :
    OrientedTriangleSpan box first (segmentMidpoint first second) (segmentMidpoint third first) (span * (1 / 2)) := by
  refine ⟨⟨held.firstInside, half_span (segmentMidpoint_normSq_left first second) held.firstSpan⟩,
    ⟨midpoint_inside held.firstInside held.secondInside, ?_⟩,
    ⟨midpoint_inside held.thirdInside held.firstInside,
      half_span (segmentMidpoint_normSq_right third first) held.thirdSpan⟩, ?_⟩
  · have same := congrArg (fun middle => normSq (middle - segmentMidpoint first second))
      (segmentMidpoint_reverse first third)
    exact half_span (same.trans (segmentMidpoint_normSq_parallel first third second)) held.secondSpan
  · exact (Arithmetic.mul_nonneg_direct (by decide) held.oriented).trans_eq
      (coordinateTriangleArea_midpoint_corner first second third).symm

/-- The center child preserves orientation and has the half span. -/
private theorem center (held : OrientedTriangleSpan box first second third span) :
    OrientedTriangleSpan box (segmentMidpoint first second) (segmentMidpoint second third)
      (segmentMidpoint third first) (span * (1 / 2)) := by
  let ab := segmentMidpoint first second
  let bc := segmentMidpoint second third
  let ca := segmentMidpoint third first
  have abBound : normSq (bc - ab) = (1 / 4 : Rational) * normSq (third - first) :=
    (congrArg (fun vertex => normSq (bc - vertex)) (segmentMidpoint_reverse second first)).trans
      (segmentMidpoint_normSq_parallel second third first)
  have bcBound : normSq (ca - bc) = (1 / 4 : Rational) * normSq (first - second) :=
    (congrArg (fun vertex => normSq (ca - vertex)) (segmentMidpoint_reverse third second)).trans
      (segmentMidpoint_normSq_parallel third first second)
  have caBound : normSq (ab - ca) = (1 / 4 : Rational) * normSq (second - third) :=
    (congrArg (fun vertex => normSq (ab - vertex)) (segmentMidpoint_reverse first third)).trans
      (segmentMidpoint_normSq_parallel first second third)
  exact ⟨⟨midpoint_inside held.firstInside held.secondInside,
      half_span abBound ((Gaussian.Norm.Bounds.normSq_sub_symm third first).trans_le held.thirdSpan)⟩,
    ⟨midpoint_inside held.secondInside held.thirdInside,
      half_span bcBound ((Gaussian.Norm.Bounds.normSq_sub_symm first second).trans_le held.firstSpan)⟩,
    ⟨midpoint_inside held.thirdInside held.firstInside,
      half_span caBound ((Gaussian.Norm.Bounds.normSq_sub_symm second third).trans_le held.secondSpan)⟩,
    (Arithmetic.mul_nonneg_direct (by decide) held.oriented).trans_eq
      (coordinateTriangleArea_midpoint_center first second third).symm⟩

end OrientedTriangleSpan

/-- The original triangle's signed energy at finite depth has a geometrically decreasing loss.

The four midpoint children quarter the coordinate area and halve the
side bound. At the stated depth the same original cubic estimate pays
each child. The signed internal edges cancel exactly.
-/
public theorem dyadicTriangleBoundaryEnergy_lower {polynomial : CoefficientPolynomial} {box : Box}
    (primitive : DensePrimitive polynomial box) {first second third : Canonical}
    {span : Rational} (nonnegative : 0 ≤ span) (held : OrientedTriangleSpan box first second third span)
    (depth : Nat) :
    let read := fun point => Polygon.energyPrimitivePoint (primitive.value.eval point)
    let factor := 1 + 2 * primitive.remainderBound
    let loss := factor * (2 * Bounds.Box.denseEvalNormMajorant polynomial box + 3)
    factor * (span * (1 / 2 : Rational) ^ depth) ≤ 1 →
    -(loss * span ^ 3 * (1 / 2 : Rational) ^ depth) ≤ dyadicTriangleBoundaryEnergy read first second third depth := by
  intro read factor loss
  induction depth generalizing first second third span with
  | zero =>
      intro unit
      have childUnit : factor * span ≤ 1 :=
        (congrArg (fun scale => factor * scale) (Rat.Fraction.Field.mul_one_direct span)).symm.le.trans unit
      have base := primitive_energy_lower_cubic primitive held.firstInside held.secondInside held.thirdInside
        rfl rfl rfl span nonnegative held.firstSpan
        ((Gaussian.Norm.Bounds.normSq_sub_symm third first).trans_le held.thirdSpan) held.oriented childUnit
      exact (show -(loss * span ^ 3 * (1 / 2 : Rational) ^ 0) = -(loss * span ^ 3) by
        rw [pow_zero, Rat.Fraction.Field.mul_one_direct]).trans_le
          (base.trans_eq (dyadicTriangleBoundaryEnergy_zero read first second third).symm)
  | succ depth previous =>
      intro unit
      let half : Rational := 1 / 2
      let smaller := span * half
      let charge := -(loss * smaller ^ 3 * half ^ depth)
      have halfNonnegative : 0 ≤ half := by decide
      have smallerNonnegative : 0 ≤ smaller := Arithmetic.mul_nonneg_direct nonnegative halfNonnegative
      have paid : factor * (smaller * half ^ depth) ≤ 1 := by
        have same : smaller * half ^ depth = span * half ^ (depth + 1) := by
          rw [pow_succ]
          dsimp only [smaller]
          ring1
        exact (congrArg (factor * ·) same).trans_le unit
      have firstPaid := previous smallerNonnegative held.corner paid
      have secondPaid := previous smallerNonnegative held.rotate.corner.rotate.rotate paid
      have thirdPaid := previous smallerNonnegative held.rotate.rotate.corner.rotate paid
      have fourthPaid := previous smallerNonnegative held.center paid
      have leaves := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstPaid secondPaid) thirdPaid) fourthPaid
      have total : -(loss * span ^ 3 * half ^ (depth + 1)) = charge + charge + charge + charge := by
        have factorHalf : 4 * half ^ 3 = half := by decide
        calc
          _ = -(loss * span ^ 3 * half ^ depth * half) := by rw [pow_succ]; ring1
          _ = -(loss * span ^ 3 * half ^ depth * (4 * half ^ 3)) :=
            congrArg (fun step => -(loss * span ^ 3 * half ^ depth * step)) factorHalf.symm
          _ = _ := by dsimp only [charge, smaller]; ring1
      exact total.trans_le (leaves.trans_eq (dyadicTriangleBoundaryEnergy_subdivide read first second third depth).symm)

end Purelib.Integration.Energy.AffineTriangle
