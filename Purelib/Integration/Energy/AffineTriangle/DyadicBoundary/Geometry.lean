module

public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Edge
public import Purelib.Geometry.Triangles.SignedArea
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # Exact scale and orientation of the four midpoint children -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Gaussian.Cast
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The first half displacement is the original complete displacement times one half. -/
private theorem left_displacement (first last : Canonical) :
    segmentMidpoint first last - first = Path.ofCoordinate (1 / 2) * (last - first) := by
  change first + Path.ofCoordinate (1 / 2) * (last - first) - first = _
  ring1

/-- Two midpoints with the same starting vertex differ by half their original outer displacement. -/
private theorem parallel_displacement (first target source : Canonical) :
    segmentMidpoint first target - segmentMidpoint first source =
      Path.ofCoordinate (1 / 2) * (target - source) := by
  change (first + Path.ofCoordinate (1 / 2) * (target - first)) -
    (first + Path.ofCoordinate (1 / 2) * (source - first)) = _
  ring1

/-- A line joining two original midpoints has one quarter of the opposite original edge quadrance. -/
public theorem segmentMidpoint_normSq_parallel (first target source : Canonical) :
    normSq (segmentMidpoint first target - segmentMidpoint first source) =
      (1 / 4 : Rational) * normSq (target - source) := by
  rw [parallel_displacement, Gaussian.Norm.Basic.normSq_mul]
  have half : normSq (Path.ofCoordinate (1 / 2)) = 1 / 4 := by decide
  rw [half]

/-- Multiplying both actual triangle displacements by one half quarters their signed area. -/
private theorem coordinate_area_scaled {a b c x y z : Canonical}
    (first : b - a = Path.ofCoordinate (1 / 2) * (y - x))
    (second : c - a = Path.ofCoordinate (1 / 2) * (z - x)) :
    coordinateTriangleArea a b c = (1 / 4 : Rational) * coordinateTriangleArea x y z := by
  change ((b - a).re * (c - a).im - (b - a).im * (c - a).re) / 2 =
    (1 / 4 : Rational) * (((y - x).re * (z - x).im - (y - x).im * (z - x).re) / 2)
  rw [first, second]
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
    Gaussian.Cast.ofCoordinate_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
  have factor : ((2 : Rational)⁻¹) ^ 2 = (4 : Rational)⁻¹ := by decide
  calc
    _ = (2 : Rational)⁻¹ ^ 2 * (((y - x).re * (z - x).im - (y - x).im * (z - x).re) *
        (2 : Rational)⁻¹) := by ring1
    _ = _ := by rw [factor]; rfl

/-- The positively ordered corner child keeps one quarter of the original signed coordinate area. -/
public theorem coordinateTriangleArea_midpoint_corner (first second third : Canonical) :
    coordinateTriangleArea first (segmentMidpoint first second) (segmentMidpoint third first) =
      (1 / 4 : Rational) * coordinateTriangleArea first second third :=
  coordinate_area_scaled (left_displacement first second)
    ((congrArg (· - first) (segmentMidpoint_reverse first third)).trans (left_displacement first third))

/-- The three midpoint corners in boundary order keep one quarter of the original signed coordinate area. -/
public theorem coordinateTriangleArea_midpoint_center (first second third : Canonical) :
    coordinateTriangleArea (segmentMidpoint first second) (segmentMidpoint second third)
      (segmentMidpoint third first) = (1 / 4 : Rational) * coordinateTriangleArea first second third := by
  have firstHalf : segmentMidpoint second third - segmentMidpoint first second =
      Path.ofCoordinate (1 / 2) * (third - first) :=
    (congrArg (segmentMidpoint second third - ·) (segmentMidpoint_reverse second first)).trans
      (parallel_displacement second third first)
  have secondHalf : segmentMidpoint third first - segmentMidpoint first second =
      Path.ofCoordinate (1 / 2) * (third - second) :=
    (congrArg (· - segmentMidpoint first second) (segmentMidpoint_reverse first third)).trans
      (parallel_displacement first third second)
  have shifted : coordinateTriangleArea (0 : Canonical) (third - first) (third - second) =
      coordinateTriangleArea first second third := by
    unfold coordinateTriangleArea
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have toFirst : segmentMidpoint second third - segmentMidpoint first second =
      Path.ofCoordinate (1 / 2) * ((third - first) - 0) := firstHalf.trans (by ring1)
  have toSecond : segmentMidpoint third first - segmentMidpoint first second =
      Path.ofCoordinate (1 / 2) * ((third - second) - 0) := secondHalf.trans (by ring1)
  exact (coordinate_area_scaled toFirst toSecond).trans (congrArg ((1 / 4 : Rational) * ·) shifted)

end Purelib.Integration.Energy.AffineTriangle
