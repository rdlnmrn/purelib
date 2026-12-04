module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm.Bounds
import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # The original physical enclosure and coordinate floors of a generated polygon square -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (AbsoluteBounds)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The actual generated square coordinates admit a uniform squared denominator floor of one. -/
def squareCoordinateFloors (surface : triangles.Surface) (cell : SquareCell triangles) :
    {floor : VectorData Rational 2 //
      RationalMap.DenominatorFloors Box.unit (vectorOfFn (environment (surface.squareMap cell))) floor} := by
  let lower : VectorData Rational 2 := vectorOfFn fun _ => 1
  refine ⟨lower, fun index => ?_⟩
  dsimp only [lower]
  rw [vectorOfFn_apply]
  refine ⟨by decide, fun tag inside => ?_⟩
  let point : Point Rational := ⟨tag.re, tag.im⟩
  rw [vectorOfFn_apply]
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide)
      (surface.squareMap_coordinate_denominator cell point inside index) 2)

/-- Construct a physical enclosing rectangle using the original two rational chart coordinates.

The magnitude bounds use their uniform positive floors on the original
unit square. Metric admissibility is still evaluated on the exact image.
-/
def squareEnclosure (surface : triangles.Surface) (cell : SquareCell triangles)
    (floors : {floor : VectorData Rational 2 //
      RationalMap.DenominatorFloors Box.unit (vectorOfFn (environment (surface.squareMap cell))) floor}) :
    {box : Box // ∀ point, surface.squareImage cell point → box.Contains ⟨point.x, point.y⟩} := by
  let map := surface.squareMap cell
  let bound (index : Fin 2) := AbsoluteBounds.ofQuotient (environment map index) Box.unit (floors.val.get index)
    (floors.property index).1 (fun tag inside => by
      have paid := (floors.property index).2 tag inside
      rwa [vectorOfFn_apply] at paid)
  let x := (bound 0).val.value
  let y := (bound 1).val.value
  let box : Box := ⟨-x, x, -y, y, Arithmetic.neg_le_self_of_nonnegative (bound 0).property.1,
    Arithmetic.neg_le_self_of_nonnegative (bound 1).property.1⟩
  refine ⟨box, ?_⟩
  intro physical member
  obtain ⟨point, inside, image⟩ := member
  have read (index : Fin 2) :
      environment physical index = (environment map index).eval (environment point) :=
    image ▸ map.coordinate_eval point index
  have first := (bound 0).magnitude ⟨point.x, point.y⟩ inside
  have last := (bound 1).magnitude ⟨point.x, point.y⟩ inside
  dsimp only at first last
  rw [← read 0] at first
  rw [← read 1] at last
  change Fraction.abs physical.x ≤ x at first
  change Fraction.abs physical.y ≤ y at last
  exact ⟨(Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans first)).trans_eq (by ring1),
    (Basic.le_max_left _ _).trans first,
    (Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans last)).trans_eq (by ring1),
    (Basic.le_max_left _ _).trans last⟩

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
