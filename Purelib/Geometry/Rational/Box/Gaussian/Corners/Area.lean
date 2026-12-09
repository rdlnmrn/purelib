module

public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Triangles.SignedArea
import Purelib.Tactic.Ring

/-! # Oriented areas of the two corner triangles of a rational rectangle -/

public section

namespace Purelib.Geometry.Rational.Box.Gaussian.Corners

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The counterclockwise lower corner triangle has half the original rectangle's content. -/
theorem lower_area (box : Box) :
    coordinateTriangleArea (lowerLeft box) (lowerRight box) (upperRight box) =
      Content.boxContent box / 2 := by
  dsimp only [coordinateTriangleArea, lowerLeft, lowerRight, upperRight,
    Content.boxContent, Box.widthX, Box.widthY, Gaussian.Components.Basic.point]
  apply congrArg (fun value : Fraction.Rational => value / 2)
  ring0

/-- The counterclockwise upper corner triangle has half the same original rectangle's content. -/
theorem upper_area (box : Box) :
    coordinateTriangleArea (lowerLeft box) (upperRight box) (upperLeft box) =
      Content.boxContent box / 2 := by
  dsimp only [coordinateTriangleArea, lowerLeft, upperRight, upperLeft,
    Content.boxContent, Box.widthX, Box.widthY, Gaussian.Components.Basic.point]
  apply congrArg (fun value : Fraction.Rational => value / 2)
  ring0

end Purelib.Geometry.Rational.Box.Gaussian.Corners
