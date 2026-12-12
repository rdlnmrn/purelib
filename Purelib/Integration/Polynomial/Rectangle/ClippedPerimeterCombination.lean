module
import Purelib.Algebra.FiniteSum.Fin

import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Topology.Surface.Sewing.BilinearCombination
import Purelib.Integration.Readings.RectangularObservationAssembly
public import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Integration.Polynomial.Rectangle.ClippedBoundaryCombination
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Periods.BilinearGridBoundary
import Purelib.Integration.Readings.RectangularObservationOwners
import Purelib.Integration.Polynomial.Rectangle.Boundary.Assembly
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid

open Purelib.Integration.InverseModel
open Purelib.Integration.Readings

open Purelib.Integration.Rectangular

open Purelib.Approximation.InverseRootPolynomial
open Purelib.Geometry.Rectangle.Partition

public section

/-! Coefficient expansion of each retained perimeter side, including its
owner-junction chords. This keeps the physical component selection intact. -/

namespace Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterCombination

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add)
attribute [local congr] Purelib.Algebra.FiniteSum.Fin.sumFin_congr
variable {columns rows leftCount rightCount : Nat} {geometry :
  RectangularInverseModels.Geometry columns rows}
  {cuts : RectangularSegmentSplitting.GridCuts geometry} {box :
    Box} {mesh :
    RectangularObservationMesh.ObservationMesh cuts box}
  (left : Fin leftCount → Gaussian) (right : Fin rightCount →
    Gaussian)
  (first : Fin leftCount → Fin (columns + 1) → Fin (rows + 1) →
    Gaussian →
    Gaussian)
  (second : Fin rightCount → Fin (columns + 1) → Fin (rows + 1) →
    Gaussian →
    Gaussian)
  {assembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly mesh (fun column
    row point =>
    ⟨sumFin (fun i => left i * first i column row point),
      sumFin (fun j => right j * second j column row point)⟩)}
  (perimeter : assembly.Perimeter)
  {pairs : (i : Fin leftCount) → (j : Fin rightCount) →
    RectangularObservationAssembly.ObservationMesh.ClippedAssembly mesh
    (fun column row point => ⟨first i column row point, second j column row point⟩)}
  (perimeters : (i : Fin leftCount) → (j : Fin rightCount) → (pairs i j).Perimeter)

section
open Purelib.Algebra
open Purelib.Geometry.Rectangle.Partition
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Topology.Surface.Sewing
/-- The retained stitched bottom perimeter area is the double weighted sum of the original pair perimeters' bottom
areas. -/
theorem bottom_combination :
    perimeter.bottom = sumFin (fun i => sumFin (fun j => left i * right j * (perimeters i
      j).bottom)) := by
  rw [perimeter.bottom_eq]
  simp only [(perimeters _ _).bottom_eq, assembly.sides_eq, assembly.corners_eq,
    (pairs _ _).sides_eq, (pairs _ _).corners_eq, RectangularObservationMesh.ObservationMesh.sideGrid,
      RectangularObservationMesh.ObservationMesh.cellSides, RectangularObservationMesh.ObservationMesh.cornerGrid,
    PreparedBoxBoundary.horizontalBoundary_combination,
    BilinearCombination.edgeArea_combination, mul_add, sumFin_add]
  rw [BilinearCombination.sumFin_combination, BilinearCombination.sumFin_combination]

/-- The retained stitched right perimeter area is the double weighted sum of the original pair perimeters' right areas.
-/
theorem right_combination :
    perimeter.right = sumFin (fun i => sumFin (fun j => left i * right j * (perimeters i
      j).right)) := by
  rw [perimeter.right_eq]
  simp only [(perimeters _ _).right_eq, assembly.sides_eq, assembly.corners_eq,
    (pairs _ _).sides_eq, (pairs _ _).corners_eq, RectangularObservationMesh.ObservationMesh.sideGrid,
      RectangularObservationMesh.ObservationMesh.cellSides, RectangularObservationMesh.ObservationMesh.cornerGrid,
    PreparedBoxBoundary.verticalBoundary_combination,
    BilinearCombination.edgeArea_combination, mul_add, sumFin_add]
  rw [BilinearCombination.sumFin_combination, BilinearCombination.sumFin_combination]

/-- The retained stitched top perimeter area is the double weighted sum of the original pair perimeters' top areas. -/
theorem top_combination :
    perimeter.top = sumFin (fun i => sumFin (fun j => left i * right j * (perimeters i
      j).top)) := by
  rw [perimeter.top_eq]
  simp only [(perimeters _ _).top_eq, assembly.sides_eq, assembly.corners_eq,
    (pairs _ _).sides_eq, (pairs _ _).corners_eq, RectangularObservationMesh.ObservationMesh.sideGrid,
      RectangularObservationMesh.ObservationMesh.cellSides, RectangularObservationMesh.ObservationMesh.cornerGrid,
    PreparedBoxBoundary.horizontalBoundary_combination,
    BilinearCombination.edgeArea_combination, mul_add, sumFin_add]
  rw [BilinearCombination.sumFin_combination, BilinearCombination.sumFin_combination]

/-- The retained stitched left perimeter area is the double weighted sum of the original pair perimeters' left areas. -/
theorem left_combination :
    perimeter.left = sumFin (fun i => sumFin (fun j => left i * right j * (perimeters i
      j).left)) := by
  rw [perimeter.left_eq]
  simp only [(perimeters _ _).left_eq, assembly.sides_eq, assembly.corners_eq,
    (pairs _ _).sides_eq, (pairs _ _).corners_eq, RectangularObservationMesh.ObservationMesh.sideGrid,
      RectangularObservationMesh.ObservationMesh.cellSides, RectangularObservationMesh.ObservationMesh.cornerGrid,
    PreparedBoxBoundary.verticalBoundary_combination,
    BilinearCombination.edgeArea_combination, mul_add, sumFin_add]
  rw [BilinearCombination.sumFin_combination, BilinearCombination.sumFin_combination]

end

end Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterCombination
