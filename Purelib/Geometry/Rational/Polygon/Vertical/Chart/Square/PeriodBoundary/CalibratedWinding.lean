module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.Frame
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.Winding
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Data.List.Flatten

/-! # The original calibrated polygon word has the independent Euler winding -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Triangles.Crossing
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Triangles.Surface.SquareBoundaryJets (AnglePiece componentWord)

variable {loops : List (List (Point Rational))} {region : Region loops}

/-- The true corner uses an admitted point in the original incoming half-side chart. -/
theorem cornerAdmitted (jets : region.surface.SquareBoundaryJets) {metric : Field}
    (admission : ∀ cell, metric.Admission (region.surface.squareImage cell))
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) : metric.Admitted (jets.cornerPoint slot) := by
  let incoming := jets.last.get slot
  let side := Triangles.Surface.SquareSide.lastHalf (region.surface.exteriorCorner slot)
  have inside := incoming.admitted (admission side.1) 1 (by decide +kernel) (by decide +kernel)
  have point := side.positionMap_eval region.surface incoming 1 (by decide +kernel) (by decide +kernel)
  rw [point] at inside
  exact inside

/-- All calibrated exterior occurrences together have the independently counted Euler winding.

The two original projective half-sides of each edge keep their own scans.
Their fixed native rays give zero crossings. The true affine corner uses
exactly its original winding scan under its positive fixed metric frame.
-/
theorem calibratedCrossings_euler (jets : region.surface.SquareBoundaryJets) (metric : Field)
    (admission : ∀ cell, metric.Admission (region.surface.squareImage cell))
    (grid : Quadrature) (written : region.WindingCheck) (accepted : written.fans.Accepted)
    (cornerScans : ∀ slot, Comparison (nativeCornerEdge jets slot) 1)
    (originalCorners : ∀ slot, (cornerScans slot).traversal.turn =
      (written.fans.exteriorScan accepted (by decide +kernel) slot).traversal.turn)
    (scans : ∀ piece, Comparison (jets.calibratedSource metric grid piece).2.edge 1)
    (sideZero : ∀ slot side, (scans (.inl (slot, side))).traversal.crossings = 0) :
    let word := region.surface.boundary.decomposition.components.flatMap (componentWord region.surface)
    ((word.map fun piece => (scans piece).traversal.crossings).foldl Int.add 0) =
      region.triangles.mesh.triangulation.eulerCharacteristic := by
  let components := region.surface.boundary.decomposition.components
  let slots := components.flatMap (fun component => component.nodes)
  let expand (slot : Fin region.triangles.mesh.triangulation.boundary.length) : List (AnglePiece region.triangles) :=
    [.inl (slot, false), .inl (slot, true), .inr slot]
  let signed (piece : AnglePiece region.triangles) := (scans piece).traversal.crossings
  let native (slot : Fin region.triangles.mesh.triangulation.boundary.length) :=
    (cornerScans slot).traversal.crossings
  have original : components.flatMap (componentWord region.surface) = slots.flatMap expand :=
    (Flatten.flatMap_assoc_direct _ _ _).symm
  have agrees (slot : Fin region.triangles.mesh.triangulation.boundary.length) : signed (.inr slot) = native slot :=
    (metric.formAt (jets.cornerPoint slot)).calibratedCorner_crossings_eq grid
      (jets.incomingRay slot) (jets.outgoingRay slot) (cornerAdmitted jets admission slot).2
      (cornerScans slot) (scans (.inr slot))
  have count (entries : List (Fin region.triangles.mesh.triangulation.boundary.length)) (initial : Int) :
      (((entries.flatMap expand).map signed).foldl Int.add initial) =
        ((entries.map native).foldl Int.add initial) := by
    induction entries generalizing initial with
    | nil => rfl
    | cons slot remaining maintained =>
      change (((remaining.flatMap expand).map signed).foldl Int.add
        (Int.add (Int.add (Int.add initial (signed (.inl (slot, false))))
          (signed (.inl (slot, true)))) (signed (.inr slot)))) = _
      have first : signed (.inl (slot, false)) = 0 := sideZero slot false
      have last : signed (.inl (slot, true)) = 0 := sideZero slot true
      have zero (value : Int) : Int.add value 0 = value := Int.add_zero value
      rw [first, last, agrees, zero, zero]
      exact maintained _
  dsimp only
  rw [original]
  exact (count slots 0).trans (nativeCornerCrossings_euler jets written accepted cornerScans originalCorners)

end Purelib.Geometry.Rational.Polygon.Vertical.Region

end
