module

import Purelib.Geometry.Triangles.BoxArea
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import clients for the original box and signed triangle area. -/

namespace TestPurelib.Geometry.TriangleBoxArea

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian.Corners
open Purelib.Geometry.Triangles.BoxArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

example (box : Box) (a b c : Canonical)
    (ha : box.Contains a) (hb : box.Contains b) (hc : box.Contains c) :
    Fraction.abs (coordinateTriangleArea a b c) ≤ box.widthX * box.widthY :=
  abs_coordinateTriangleArea_le box a b c ha hb hc

example : coordinateTriangleArea (lowerLeft Box.unit) (upperRight Box.unit)
    (lowerRight Box.unit) = (-1 : Rational) / 2 := by decide

example : coordinateTriangleArea (lowerLeft Box.unit) (lowerLeft Box.unit)
    (upperRight Box.unit) = 0 := by decide

example : coordinateTriangleArea (lowerLeft Box.unit) (lowerRight Box.unit)
    (upperRight Box.unit) = (1 : Rational) / 2 := by decide

example : Fraction.abs (coordinateTriangleArea (lowerLeft Box.unit) (upperRight Box.unit)
    (lowerRight Box.unit)) ≤ Box.unit.widthX * Box.unit.widthY :=
  abs_coordinateTriangleArea_le Box.unit (lowerLeft Box.unit) (upperRight Box.unit)
    (lowerRight Box.unit) (by decide) (by decide) (by decide)

example : Fraction.abs (coordinateTriangleArea (lowerLeft Box.unit) (lowerLeft Box.unit)
    (upperRight Box.unit)) ≤ Box.unit.widthX * Box.unit.widthY :=
  abs_coordinateTriangleArea_le Box.unit (lowerLeft Box.unit) (lowerLeft Box.unit)
    (upperRight Box.unit) (by decide) (by decide) (by decide)

example : Fraction.abs (coordinateTriangleArea (lowerLeft Box.unit) (lowerRight Box.unit)
    (upperRight Box.unit)) ≤ Box.unit.widthX * Box.unit.widthY :=
  abs_coordinateTriangleArea_le Box.unit (lowerLeft Box.unit) (lowerRight Box.unit)
    (upperRight Box.unit) (by decide) (by decide) (by decide)

end TestPurelib.Geometry.TriangleBoxArea
