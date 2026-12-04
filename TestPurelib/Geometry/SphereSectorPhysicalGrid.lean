module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
meta import Purelib.Data.Rat.Fraction

/-! Independent clients of the original dyadic sector grid reading. -/

namespace TestPurelib.Geometry.SphereSectorPhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space.Sphere.Stereographic (density)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The retained corner is rotated into the original second quadrant. -/
example : PhysicalGrid.sample 1 ((1, 0) : Grid.Index 2) =
    (⟨0, 1 / 2⟩ : Point Rational) := by decide

/-- Circle endpoints are included by the original closed sector test. -/
example : (PhysicalGrid.Cell.build 0 ((3, 4) : Grid.Index 5)).included = true := by decide

/-- Both separate boundary payments are available to an ordinary-import client. -/
example {quarter depth} (reading : PhysicalGrid.Reading quarter depth) :
    reading.grid.circleArea ≤ (4 : Rational) / ((2 ^ depth : Nat) : Rational) ∧
      reading.grid.axisArea ≤ (2 : Rational) / ((2 ^ depth : Nat) : Rational) :=
  reading.boundary_payments

/-- Every retained original corner remains in its actual closed quadrant square. -/
example {n : Nat} (positive : 0 < n) (quarter : Purelib.Geometry.Plane.Quadrant)
    (index : Grid.Index n) : Grid.QuadrantContains quarter index (PhysicalGrid.sample quarter index) :=
  PhysicalGrid.sample_contains positive quarter index

/-- The signed value in every cached sample has the original density magnitude bound. -/
example {n : Nat} {quarter : Purelib.Geometry.Plane.Quadrant} (cell : PhysicalGrid.Cell quarter n) :
    -4 ≤ cell.signedDensity ∧ cell.signedDensity ≤ 0 := cell.signedDensity_range

/-- Actual rotated points in one original square use the signed density mesh estimate. -/
example {n : Nat} (positive : 0 < n) (quarter : Quadrant) (index : Grid.Index n)
    (first last : Canonical)
    (firstInside : Grid.Contains index (⟨first.re, first.im⟩ : Point Rational))
    (lastInside : Grid.Contains index (⟨last.re, last.im⟩ : Point Rational)) :
    (-density.eval (Point.environment (Quadrant.rotate quarter (⟨first.re, first.im⟩ : Point Rational))) -
      -density.eval (Point.environment (Quadrant.rotate quarter (⟨last.re, last.im⟩ : Point Rational)))) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) :=
  PhysicalGrid.signed_density_square positive quarter index first last firstInside lastInside

/-- An original sector disagreement is retained by the same circle candidate cache. -/
example {n : Nat} (grid : Grid.BoundaryGrid n) (quarter : Quadrant) (index : Grid.Index n)
    (first last : Point Rational) (firstSquare : Grid.QuadrantContains quarter index first)
    (lastSquare : Grid.QuadrantContains quarter index last) (inside : Contains quarter first)
    (outside : ¬ Contains quarter last) : index ∈ grid.circleCells :=
  PhysicalGrid.circle_of_sector_disagreement grid quarter index first last firstSquare lastSquare inside outside

/-- Boundary contributions have the same finite signed difference bound. -/
example {n m : Nat} {firstQuarter lastQuarter : Quadrant}
    (first : PhysicalGrid.Cell firstQuarter n) (last : PhysicalGrid.Cell lastQuarter m) :
    -4 ≤ first.contribution - last.contribution ∧ first.contribution - last.contribution ≤ 4 :=
  first.contribution_difference last

/-- A refined original sample stays inside the parent's actual closed square. -/
example {n : Nat} (positive : 0 < n) (quarter : Quadrant) (index : Grid.Index n)
    (horizontal vertical : Fin 2) :
    Grid.QuadrantContains quarter index (PhysicalGrid.sample quarter (Grid.child index horizontal vertical)) :=
  PhysicalGrid.child_sample_contains positive quarter index horizontal vertical

/-- The actual fourth-quadrant child sample has the parent's mesh oscillation bound. -/
example {n : Nat} (positive : 0 < n) (index : Grid.Index n) (horizontal vertical : Fin 2) :
    ((PhysicalGrid.Cell.build 3 index).signedDensity -
      (PhysicalGrid.Cell.build 3 (Grid.child index horizontal vertical)).signedDensity) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) :=
  PhysicalGrid.child_signed_density_square positive 3 index horizontal vertical

/-- A parent-child sector disagreement is paid by the original circle cache in either direction. -/
example {n : Nat} (grid : Grid.BoundaryGrid n) (quarter : Quadrant) (index : Grid.Index n)
    (horizontal vertical : Fin 2)
    (outside : (PhysicalGrid.Cell.build quarter index).included = false)
    (inside : (PhysicalGrid.Cell.build quarter (Grid.child index horizontal vertical)).included = true) :
    index ∈ grid.circleCells :=
  PhysicalGrid.child_disagreement_circle_reverse grid quarter index horizontal vertical outside inside

/-- The reading's exact value is available over its original indexed grid. -/
example {quarter depth} (reading : PhysicalGrid.Reading quarter depth) :
    reading.value = FiniteSum.Rational.Squares.coordinateSum
      ((Grid.squares (2 ^ depth)).map (fun index =>
        (PhysicalGrid.Cell.build quarter index).contribution)) * Grid.area (2 ^ depth) :=
  reading.value_eq_indexed_sum

/-- The next reading is regrouped through the actual four original children. -/
example {quarter depth} (reading : PhysicalGrid.Reading quarter (depth + 1)) :
    reading.value = FiniteSum.Rational.Squares.coordinateSum
      ((Grid.squares (2 ^ depth)).map (fun index =>
        FiniteSum.Fin.sumFin (fun horizontal : Fin 2 =>
          FiniteSum.Fin.sumFin (fun vertical : Fin 2 =>
            (PhysicalGrid.Cell.build quarter
              (PhysicalGrid.nextIndex depth (Grid.child index horizontal vertical))).contribution)))) *
      Grid.area (2 ^ (depth + 1)) :=
  reading.value_eq_children

/-- The next third-quadrant child has the original parent's linear mesh payment away from the circle. -/
example {depth} (reading : PhysicalGrid.Reading 2 depth) (index : Grid.Index (2 ^ depth))
    (horizontal vertical : Fin 2) (outside : index ∉ reading.grid.circleCells) :
    -(2000 * (1 / ((2 ^ depth : Nat) : Rational))) ≤
        (PhysicalGrid.Cell.build 2 index).contribution -
          (PhysicalGrid.Cell.build 2
            (PhysicalGrid.nextIndex depth (Grid.child index horizontal vertical))).contribution ∧
      (PhysicalGrid.Cell.build 2 index).contribution -
          (PhysicalGrid.Cell.build 2
            (PhysicalGrid.nextIndex depth (Grid.child index horizontal vertical))).contribution ≤
        2000 * (1 / ((2 ^ depth : Nat) : Rational)) :=
  reading.child_contribution_bound index horizontal vertical outside

/-- Two independently built readings use their actual retained circle and interior payments. -/
example {depth} (first : PhysicalGrid.Reading 3 depth) (last : PhysicalGrid.Reading 3 (depth + 1)) :
    -(FiniteSum.Rational.Squares.coordinateSum
        ((Grid.squares (2 ^ depth)).map (fun index => 4 * first.childPayment index)) *
        Grid.area (2 ^ (depth + 1))) ≤ first.value - last.value ∧
      first.value - last.value ≤
        FiniteSum.Rational.Squares.coordinateSum
          ((Grid.squares (2 ^ depth)).map (fun index => 4 * first.childPayment index)) *
          Grid.area (2 ^ (depth + 1)) :=
  first.adjacent_paid last

/-- Adjacent first-quadrant readings satisfy the explicit original-grid mesh bound. -/
example {depth} (first : PhysicalGrid.Reading 0 depth) (last : PhysicalGrid.Reading 0 (depth + 1)) :
    -(2016 / ((2 ^ depth : Nat) : Rational)) ≤ first.value - last.value ∧
      first.value - last.value ≤ 2016 / ((2 ^ depth : Nat) : Rational) :=
  first.adjacent_bound last

/-- A fourth-quadrant requested observation retains and pays its two original readings. -/
example (request : Rational) (positive : 0 < request) :
    let observation := PhysicalGrid.Observation.build 3 request positive;
    -request ≤ observation.first.value - observation.last.value ∧
      observation.first.value - observation.last.value ≤ request :=
  (PhysicalGrid.Observation.build 3 request positive).difference_within_request

/-- Both original boundary caches remain separately available in a requested observation. -/
example (request : Rational) (positive : 0 < request) :
    let observation := PhysicalGrid.Observation.build 1 request positive
    observation.first.grid.circleArea ≤ (4 : Rational) / ((2 ^ observation.depth : Nat) : Rational) ∧
      observation.first.grid.axisArea ≤ (2 : Rational) / ((2 ^ observation.depth : Nat) : Rational) :=
  (PhysicalGrid.Observation.build 1 request positive).first.boundary_payments

/-- A coarse positive request for a concrete second-quadrant observation. -/
private def coarseRequest : Rational := 4096

/-- The coarse request is positive. -/
private theorem coarseRequest_positive : 0 < coarseRequest := by
  change (0 : Rational) < 4096
  rewrite [show (4096 : Rational) = Purelib.Data.Rat.Fraction.Cast.fromInt 4096 from
    Purelib.Data.Rat.Fraction.Cast.natCast_eq_fromInt 4096]
  decide

/-- The independently built readings for the concrete request. -/
private def coarseObservation : PhysicalGrid.Observation 1 coarseRequest :=
  PhysicalGrid.Observation.build 1 coarseRequest coarseRequest_positive

/-- info: (0, 1, 4) -/
#guard_msgs in
#eval (coarseObservation.depth, coarseObservation.first.cells.length, coarseObservation.last.cells.length)

/-- info: (1, 1, 3, 3) -/
#guard_msgs in
#eval (coarseObservation.first.grid.circleCells.length, coarseObservation.first.grid.axisCells.length,
  coarseObservation.last.grid.circleCells.length, coarseObservation.last.grid.axisCells.length)

/-- info: (true, true) -/
#guard_msgs in
#eval (coarseObservation.first.value == (-4 : Rational), coarseObservation.last.value == (-613 / 225 : Rational))

end TestPurelib.Geometry.SphereSectorPhysicalGrid
