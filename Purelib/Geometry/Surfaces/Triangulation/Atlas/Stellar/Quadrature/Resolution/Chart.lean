module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature.Resolution
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Transport of the original chart secant to each radial quadrature -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point

/-- The coordinate distance is nonnegative for every two actual parameter points. -/
public theorem coordinateDistance_nonnegative (first last : Point Rational) :
    0 ≤ coordinateDistance first last :=
  (Arithmetic.abs_nonneg_direct _).trans (Basic.le_max_left _ _)

/-- Multiply by a coordinate in the original unit interval without enlarging a nonnegative bound. -/
private theorem mul_unit_le {factor value bound : Rational}
    (upper : factor ≤ 1) (valueNonnegative : 0 ≤ value) (paid : value ≤ bound) :
    factor * value ≤ bound :=
  ((Arithmetic.mul_le_mul_of_nonneg_right_direct upper valueNonnegative).trans_eq
    (Fraction.Field.one_mul _)).trans paid

/-- The change of the original radial product is bounded by twice the coordinate distance. -/
private theorem radial_product_le (first last : UnitPoint) :
    Fraction.abs (first.val.x * first.val.y - last.val.x * last.val.y) ≤
      2 * coordinateDistance first.val last.val := by
  let u := first.val.x - last.val.x
  let v := first.val.y - last.val.y
  let distance := coordinateDistance first.val last.val
  have dx : Fraction.abs u ≤ distance := Basic.le_max_left _ _
  have dy : Fraction.abs v ≤ distance := Basic.le_max_right _ _
  have split :
      first.val.x * first.val.y - last.val.x * last.val.y = first.val.y * u + last.val.x * v := by
    dsimp only [u, v]
    ring1
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative first.property.2.2.1,
    abs_of_nonnegative last.property.1]
  exact (Arithmetic.add_le_add_direct
    (mul_unit_le first.property.2.2.2 (Arithmetic.abs_nonneg_direct _) dx)
    (mul_unit_le last.property.2.1 (Arithmetic.abs_nonneg_direct _) dy)).trans_eq
    (by ring1)

/-- One coordinate of the affine-radial image retains the actual two edge displacements. -/
private theorem radial_coordinate_le (a b c : Rational) (first last : UnitPoint) (diameter : Rational)
    (nonnegative : 0 ≤ diameter) (initial : Fraction.abs (b - a) ≤ diameter)
    (terminal : Fraction.abs (c - b) ≤ diameter) :
    let evaluate (point : Point Rational) :=
      (1 - point.x) * a + point.x * (1 - point.y) * b + point.x * point.y * c
    Fraction.abs (evaluate first.val - evaluate last.val) ≤
      3 * diameter * coordinateDistance first.val last.val := by
  let x := first.val.x - last.val.x
  let radial := first.val.x * first.val.y - last.val.x * last.val.y
  let distance := coordinateDistance first.val last.val
  have dx : Fraction.abs x ≤ distance := Basic.le_max_left _ _
  have split :
      ((1 - first.val.x) * a + first.val.x * (1 - first.val.y) * b + first.val.x * first.val.y * c) -
        ((1 - last.val.x) * a + last.val.x * (1 - last.val.y) * b + last.val.x * last.val.y * c) =
        (b - a) * x + (c - b) * radial := by
    dsimp only [x, radial]
    ring1
  dsimp only
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct]
  have firstPaid : Fraction.abs (b - a) * Fraction.abs x ≤ diameter * distance :=
    Arithmetic.mul_le_mul_direct initial dx (Arithmetic.abs_nonneg_direct _) nonnegative
  have lastPaid : Fraction.abs (c - b) * Fraction.abs radial ≤ diameter * (2 * distance) :=
    Arithmetic.mul_le_mul_direct terminal (radial_product_le first last)
      (Arithmetic.abs_nonneg_direct _) nonnegative
  exact (Arithmetic.add_le_add_direct firstPaid lastPaid).trans_eq (by dsimp only [distance]; ring1)

/-- The affine-radial map inherits a three-diameter secant from the actual child vertices. -/
public theorem radialPoint_distance_le (triangle : Triangle) (first last : UnitPoint)
    (diameter : Rational) (nonnegative : 0 ≤ diameter)
    (initial : coordinateDistance triangle.second triangle.first ≤ diameter)
    (terminal : coordinateDistance triangle.third triangle.second ≤ diameter) :
    coordinateDistance (triangle.radialPoint first.val) (triangle.radialPoint last.val) ≤
      3 * diameter * coordinateDistance first.val last.val := by
  apply Basic.max_le
  · exact radial_coordinate_le triangle.first.x triangle.second.x triangle.third.x first last diameter nonnegative
      ((Basic.le_max_left _ _).trans initial) ((Basic.le_max_left _ _).trans terminal)
  · exact radial_coordinate_le triangle.first.y triangle.second.y triangle.third.y first last diameter nonnegative
      ((Basic.le_max_right _ _).trans initial) ((Basic.le_max_right _ _).trans terminal)

/-- The original density and its original-domain secant pay the actual determinant-weighted radial source.

The bound uses only the original chart's magnitude, coordinate slope and
diameter. The child's affine determinant remains outside this estimate and
continues to multiply its exact quadrature.
-/
public theorem radialSource_secant (triangle : Triangle)
    (density : ∀ point, triangle.Contains point → Rational)
    (magnitude slope diameter : Rational) (slopeNonnegative : 0 ≤ slope) (diameterNonnegative : 0 ≤ diameter)
    (valueBound : ∀ point inside, Fraction.abs (density point inside) ≤ magnitude)
    (secant : ∀ first last insideFirst insideLast,
      Fraction.abs (density first insideFirst - density last insideLast) ≤ slope * coordinateDistance first last)
    (initial : coordinateDistance triangle.second triangle.first ≤ diameter)
    (terminal : coordinateDistance triangle.third triangle.second ≤ diameter)
    (first last : UnitPoint) :
    Fraction.abs (triangle.radialSource density first - triangle.radialSource density last) ≤
      (magnitude + 3 * diameter * slope) * coordinateDistance first.val last.val := by
  let p := triangle.radialPoint first.val
  let q := triangle.radialPoint last.val
  let pi := triangle.radialPoint_contains first.val ⟨first.property.1, first.property.2.1⟩ first.property.2.2
  let qi := triangle.radialPoint_contains last.val ⟨last.property.1, last.property.2.1⟩ last.property.2.2
  let f := density p pi
  let g := density q qi
  let distance := coordinateDistance first.val last.val
  have absolute : Fraction.abs f ≤ magnitude := valueBound p pi
  have localBound : Fraction.abs (f - g) ≤ slope * (3 * diameter * distance) :=
    (secant p q pi qi).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (triangle.radialPoint_distance_le first last diameter diameterNonnegative initial terminal) slopeNonnegative)
  have localNonnegative : 0 ≤ Fraction.abs (f - g) := Arithmetic.abs_nonneg_direct _
  have within := mul_unit_le last.property.2.1 localNonnegative localBound
  have xClose : Fraction.abs (first.val.x - last.val.x) ≤ distance := Basic.le_max_left _ _
  have firstPaid : Fraction.abs (first.val.x - last.val.x) * Fraction.abs f ≤ distance * magnitude :=
    Arithmetic.mul_le_mul_direct xClose absolute (Arithmetic.abs_nonneg_direct _)
      (coordinateDistance_nonnegative first.val last.val)
  change Fraction.abs (first.val.x * f - last.val.x * g) ≤ _
  rw [show first.val.x * f - last.val.x * g =
    (first.val.x - last.val.x) * f + last.val.x * (f - g) by ring1]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative last.property.1]
  exact (Arithmetic.add_le_add_direct firstPaid within).trans_eq (by dsimp only [distance]; ring1)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Polygon
open Triangle (UnitPoint coordinateDistance)

universe u v

variable {rootVertices rootFaces : Nat} {Ambient : Type u} {Observation : Fin rootFaces → Type v}
  {original : Stokes.Triangulation rootVertices rootFaces} {charts : Charts rootFaces Ambient Observation}
  {vertices faces : Nat} (mesh : Mesh original charts vertices faces)
  (density : ∀ face point, (charts.triangles face).Contains point → Rational)

/-- Original-domain bounds provide one uniform radial-source secant at every generated geometry depth. -/
public theorem radialSource_secant (magnitude slope diameter : Rational)
    (slopeNonnegative : 0 ≤ slope) (diameterNonnegative : 0 ≤ diameter)
    (valueBound : ∀ face point inside, Fraction.abs (density face point inside) ≤ magnitude)
    (secant : ∀ face first last insideFirst insideLast,
      Fraction.abs (density face first insideFirst - density face last insideLast) ≤
        slope * coordinateDistance first last)
    (diameterBound : ∀ (face : Fin rootFaces) (first last : Point Rational),
      (charts.triangles face).Contains first → (charts.triangles face).Contains last →
        coordinateDistance first last ≤ diameter)
    (cell : Fin faces) (first last : UnitPoint) :
    Fraction.abs (mesh.radialSource density cell first - mesh.radialSource density cell last) ≤
      (magnitude + 3 * diameter * slope) * coordinateDistance first.val last.val := by
  let triangle := mesh.triangles cell
  let parent := mesh.source cell
  have edgeBound (first last : Fin 3) : coordinateDistance (triangle.vertex first) (triangle.vertex last) ≤ diameter :=
    diameterBound parent _ _
      (mesh.contained cell _ (triangle.vertex_contains first))
      (mesh.contained cell _ (triangle.vertex_contains last))
  exact triangle.radialSource_secant (fun point inside => density parent point (mesh.contained cell point inside))
    magnitude slope diameter slopeNonnegative diameterNonnegative
    (fun _ _ => valueBound _ _ _) (fun _ _ _ _ => secant _ _ _ _ _) (edgeBound 1 0) (edgeBound 2 1) first last

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
