module
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Topology.Polygon.Stokes

import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
public import Purelib.Integration.Readings.RectangularClippedLocalBoundary
import Purelib.Tactic.Ring

public section

/-! Constant primitive offsets retain exact endpoint terms on open sides
and cancel on every closed clipped rectangle. -/
namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (horizontalBoundary verticalBoundary rectangleBoundary)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationPieces)

open Purelib.Geometry
/-- Translating a horizontal primitive boundary adds exactly the difference of its endpoint ribbons. -/
theorem horizontalBoundary_add (values : Gaussian →
  PrimitivePoint) (offset : PrimitivePoint)
    (depth : Nat) (first last height : Coordinate) :
    horizontalBoundary (fun point => (values point).add offset) depth first last
      height =
      horizontalBoundary values depth first last height + edgeArea offset
        (values ⟨last, height⟩) -
        edgeArea offset (values ⟨first, height⟩) := by
  induction depth generalizing first last with
  | zero => simp only [horizontalBoundary, edgeArea, PrimitivePoint.add]; ring1
  | succ depth ih => simp only [horizontalBoundary, ih]; ring1

/-- Translating a vertical primitive boundary adds exactly the difference of its endpoint ribbons. -/
theorem verticalBoundary_add (values : Gaussian →
  PrimitivePoint) (offset : PrimitivePoint)
    (depth : Nat) (first last horizontal : Coordinate) :
    verticalBoundary (fun point => (values point).add offset) depth first last
      horizontal =
      verticalBoundary values depth first last horizontal + edgeArea offset
        (values ⟨horizontal, last⟩) -
        edgeArea offset (values ⟨horizontal, first⟩) := by
  induction depth generalizing first last with
  | zero => simp only [verticalBoundary, edgeArea, PrimitivePoint.add]; ring1
  | succ depth ih => simp only [verticalBoundary, ih]; ring1

/-- A constant primitive translation leaves the closed rectangular boundary area unchanged. -/
theorem rectangleBoundary_add (values : Gaussian →
  PrimitivePoint) (offset : PrimitivePoint) (depth : Nat) (box : Box) :
    rectangleBoundary (fun point => (values point).add offset) depth box =
      rectangleBoundary values depth box := by
  simp only [rectangleBoundary,
    horizontalBoundary_add,
    verticalBoundary_add]
  ring1

/-- Pointwise equal primitive values have the same actual horizontal dyadic boundary sum.

At each retained subdivision depth the two endpoint values agree, and the same equality applies recursively to both
ordered halves. -/
theorem horizontalBoundary_congr {first last : Gaussian
  → PrimitivePoint} (equal : ∀ point, first point = last point)
    (depth : Nat) (lower upper height : Coordinate) :
    horizontalBoundary first depth lower upper height =
      horizontalBoundary last depth lower upper height := by
  induction depth generalizing lower upper with
  | zero =>
      simp only [horizontalBoundary, equal, -eq_self, -iff_self]
      rfl
  | succ depth ih =>
      simp only [horizontalBoundary, ih, -eq_self, -iff_self]
      rfl

/-- Pointwise equal primitive values have the same actual vertical dyadic boundary sum.

At each retained subdivision depth the two endpoint values agree, and the same equality applies recursively to both
ordered halves. -/
theorem verticalBoundary_congr {first last : Gaussian →
  PrimitivePoint} (equal : ∀ point, first point = last point)
    (depth : Nat) (lower upper horizontal : Coordinate) :
    verticalBoundary first depth lower upper horizontal =
      verticalBoundary last depth lower upper horizontal := by
  induction depth generalizing lower upper with
  | zero =>
      simp only [verticalBoundary, equal, -eq_self, -iff_self]
      rfl
  | succ depth ih =>
      simp only [verticalBoundary, ih, -eq_self, -iff_self]
      rfl

/-- Pointwise equal primitive values have the same closed dyadic rectangle boundary sum.

The four original oriented side sums agree at the retained depth and rectangle coordinates. -/
theorem rectangleBoundary_congr {first last : Gaussian →
  PrimitivePoint} (equal : ∀ point, first point = last point)
    (depth : Nat) (box : Box) : rectangleBoundary first depth box =
      rectangleBoundary last depth box := by
  simp only [rectangleBoundary,
    horizontalBoundary_congr equal,
    verticalBoundary_congr equal, -eq_self, -iff_self]
  rfl

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

namespace Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh.ObservationPieces

open Purelib.Approximation.InverseRootPolynomial (Box Gaussian)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (horizontalBoundary verticalBoundary rectangleBoundary)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationPieces)

variable {columns rows : Nat} {geometry : Geometry columns rows}

open Purelib.Curves.Hyperelliptic in
open Purelib.Geometry in
/-- Independent constant owner translations preserve the total local clipped boundary area.

Each retained closed rectangle cancels its own translation ribbons, preserving the original piece list and owner
assignments. -/
theorem localBoundary_eq_of_translation
  {boxes : List Box} (pieces : ObservationPieces geometry boxes)
    (values translated : Fin (columns + 1) → Fin (rows + 1) → Gaussian → PrimitivePoint)
    (offsets : Fin (columns + 1) → Fin (rows + 1) → PrimitivePoint)
    (equal : ∀ column row point, translated column row point = (values column row point).add (offsets column row))
    (depth : Nat) : pieces.localBoundary translated depth = pieces.localBoundary values depth := by
  induction pieces with
  | nil => rfl
  | cons column row refines tail ih =>
      rw [localBoundary,
        localBoundary,
        Rectangle.Partition.PreparedBoxBoundary.rectangleBoundary_congr (equal column row),
        Rectangle.Partition.PreparedBoxBoundary.rectangleBoundary_add, ih]

end Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh.ObservationPieces
