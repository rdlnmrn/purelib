module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.RadialBand

/-! Ordinary-import clients for the original radial-band support. -/

namespace TestPurelib.Geometry.SphereSectorGridRadialBand

open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
open Purelib.Data.Rat.Fraction (Rational)

/-- A nonnegative rational width is bounded by its computed radius. -/
example (n : Nat) (delta : Rational) (nonnegative : 0 ≤ delta) :
    2 * (n : Rational) * delta + 8 ≤ (bandRadius n delta : Rational) :=
  bandRadius_bound n nonnegative

/-- A small original grid retains all its squares. -/
example (delta : Rational) :
    (bandSquares (BoundaryGrid.build 3 (by decide)) delta).length = 9 := by
  apply bandSquares_fallback_length
  intro fine
  exact (by decide : ¬ 4 ≤ 3) fine.1

/-- A wide request retains the original complete square word. -/
example {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (wide : ¬ delta ≤ 1 / 2) : bandSquares grid delta = squares n :=
  bandSquares_fallback grid delta (fun fine => wide fine.2)

/-- A fine narrow grid pays for its crossing word with the computed radius. -/
example {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) :
    (bandSquares grid delta).length ≤ 8 * n * (2 * bandRadius n delta + 1) :=
  bandSquares_length_le grid delta fine narrow

/-- Exact upper-corner equality remains a crossing. -/
example : Crossing ((2, 3) : Index 5) := by decide

/-- An original square on an axis strip can be a crossing. -/
example : Crossing ((3, 0) : Index 4) := by decide

/-- The count-based payment retains the original square area. -/
example {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) :
    bandArea grid delta ≤ ((8 * n * (2 * bandRadius n delta + 1) : Nat) : Rational) * area n :=
  bandArea_le grid delta fine narrow

/-- Arbitrary retained center bands use the actual crossing-neighborhood word. -/
example {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (nonnegative : 0 ≤ delta) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) (target : Index n)
    (band : 1 - delta ≤ (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y)
    (disk : (squareCenter target).x * (squareCenter target).x +
      (squareCenter target).y * (squareCenter target).y ≤ 1) :
    target ∈ radialNeighborhood grid (bandRadius n delta) :=
  mem_radialNeighborhood_of_center grid delta nonnegative fine narrow target band disk

/-- The axis-strip square at an exact inner-band tie is retained. -/
example : ((3, 0) : Index 4) ∈
    radialNeighborhood (BoundaryGrid.build 4 (by decide)) (bandRadius 4 (7 / 32)) := by
  apply mem_radialNeighborhood_of_center (BoundaryGrid.build 4 (by decide)) (7 / 32)
  all_goals decide

/-- The full-width endpoint includes the original square next to the other axis. -/
example : ((0, 3) : Index 4) ∈
    radialNeighborhood (BoundaryGrid.build 4 (by decide)) (bandRadius 4 (1 / 2)) := by
  apply mem_radialNeighborhood_of_center (BoundaryGrid.build 4 (by decide)) (1 / 2)
  all_goals decide

/-- A square with a shared upper corner exactly on the circle is retained. -/
example : ((2, 3) : Index 5) ∈
    radialNeighborhood (BoundaryGrid.build 5 (by decide)) (bandRadius 5 (1 / 2)) := by
  apply mem_radialNeighborhood_of_center (BoundaryGrid.build 5 (by decide)) (1 / 2)
  all_goals decide

/-- The width radius keeps exact integer ties and rounds nonintegral values upward. -/
example : bandRadius 4 0 = 8 ∧ bandRadius 4 (1 / 16) = 9 := by decide

/-- Arbitrary nonnegative narrow widths have an explicit rational area payment. -/
example {n : Nat} (grid : BoundaryGrid n) (delta : Rational)
    (nonnegative : 0 ≤ delta) (fine : 4 ≤ n) (narrow : delta ≤ 1 / 2) :
    bandArea grid delta ≤ 32 * delta + 152 / (n : Rational) :=
  bandArea_le_width grid delta nonnegative fine narrow

end TestPurelib.Geometry.SphereSectorGridRadialBand
