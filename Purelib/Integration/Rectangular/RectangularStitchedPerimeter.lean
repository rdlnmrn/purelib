module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Integration.Periods.BilinearGridBoundary

import Purelib.Integration.Polynomial.Rectangle.Boundary.Assembly
public import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Tactic.Ring

open Purelib.Integration.Periods

public section

/-! Four forward perimeter traces, assembled from the existing side and corner
caches. Top and left are reversed in the oriented exterior. -/
namespace Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh.ClippedAssembly

open Purelib.Approximation.InverseRootPolynomial (Box Gaussian)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh (ClippedAssembly)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_sub)

variable {columns rows : Nat} {geometry : Geometry columns rows} {cuts : GridCuts geometry} {box : Box}
  {mesh : ObservationMesh cuts box}
  {values : Fin (columns + 1) → Fin (rows + 1) → Gaussian → PrimitivePoint}

/-- Stitched side-sum and corner-join equalities for `Perimeter`. -/
structure PerimeterLaws (assembly : ClippedAssembly mesh values)
    (bottom right top left : Gaussian) : Prop where
  /-- The bottom cache equals its original side sum and exact horizontal corner joins. -/
  bottom_eq : bottom =
    sumFin (fun column => (assembly.sides column 0).bottom) +
    sumFin (fun column : Fin mesh.boundaryColumns =>
      edgeArea (assembly.corners column.castSucc 0).lowerRight (assembly.corners column.succ 0).lowerLeft)
  /-- The right cache equals its original side sum and exact vertical corner joins. -/
  right_eq : right =
    sumFin (fun row => (assembly.sides (Fin.last mesh.boundaryColumns) row).right) +
    sumFin (fun row : Fin mesh.boundaryRows =>
      edgeArea (assembly.corners (Fin.last mesh.boundaryColumns) row.castSucc).upperRight
        (assembly.corners (Fin.last mesh.boundaryColumns) row.succ).lowerRight)
  /-- The top cache equals its original side sum and exact horizontal corner joins. -/
  top_eq : top =
    sumFin (fun column => (assembly.sides column (Fin.last mesh.boundaryRows)).top) +
    sumFin (fun column : Fin mesh.boundaryColumns =>
      edgeArea (assembly.corners column.castSucc (Fin.last mesh.boundaryRows)).upperRight
        (assembly.corners column.succ (Fin.last mesh.boundaryRows)).upperLeft)
  /-- The left cache equals its original side sum and exact vertical corner joins. -/
  left_eq : left =
    sumFin (fun row => (assembly.sides 0 row).left) +
    sumFin (fun row : Fin mesh.boundaryRows =>
      edgeArea (assembly.corners 0 row.castSucc).upperLeft (assembly.corners 0 row.succ).lowerLeft)

/-- The four cached stitched perimeter sides of an exact clipped observation assembly.

Each side retains its original side sums and adjacent-corner join contributions, with the common
bottom-plus-right-minus-top-minus-left orientation. -/
structure Perimeter
  (assembly : ClippedAssembly mesh values) where
  /-- The cached stitched bottom boundary value. -/ bottom : Gaussian
  /-- The cached stitched right boundary value. -/ right : Gaussian
  /-- The cached stitched top boundary value. -/ top : Gaussian
  /-- The cached stitched left boundary value. -/ left : Gaussian
  /-- The stitched side-sum and corner-join equalities for all four perimeter sides. -/
  laws : PerimeterLaws assembly bottom right top left

constructive_injectivity
  Perimeter

open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh.ClippedAssembly (Perimeter)

namespace Perimeter

variable {assembly : ClippedAssembly mesh values}

/-- The bottom cache equals its original side sum and exact horizontal corner joins. -/
theorem bottom_eq (perimeter : Perimeter assembly) :
    perimeter.bottom =
      sumFin (fun column => (assembly.sides column 0).bottom) +
      sumFin (fun column : Fin mesh.boundaryColumns =>
        edgeArea (assembly.corners column.castSucc 0).lowerRight (assembly.corners column.succ 0).lowerLeft) :=
  perimeter.laws.bottom_eq

/-- The right cache equals its original side sum and exact vertical corner joins. -/
theorem right_eq (perimeter : Perimeter assembly) :
    perimeter.right =
      sumFin (fun row => (assembly.sides (Fin.last mesh.boundaryColumns) row).right) +
      sumFin (fun row : Fin mesh.boundaryRows =>
        edgeArea (assembly.corners (Fin.last mesh.boundaryColumns) row.castSucc).upperRight
          (assembly.corners (Fin.last mesh.boundaryColumns) row.succ).lowerRight) :=
  perimeter.laws.right_eq

/-- The top cache equals its original side sum and exact horizontal corner joins. -/
theorem top_eq (perimeter : Perimeter assembly) :
    perimeter.top =
      sumFin (fun column => (assembly.sides column (Fin.last mesh.boundaryRows)).top) +
      sumFin (fun column : Fin mesh.boundaryColumns =>
        edgeArea (assembly.corners column.castSucc (Fin.last mesh.boundaryRows)).upperRight
          (assembly.corners column.succ (Fin.last mesh.boundaryRows)).upperLeft) :=
  perimeter.laws.top_eq

/-- The left cache equals its original side sum and exact vertical corner joins. -/
theorem left_eq (perimeter : Perimeter assembly) :
    perimeter.left =
      sumFin (fun row => (assembly.sides 0 row).left) +
      sumFin (fun row : Fin mesh.boundaryRows =>
        edgeArea (assembly.corners 0 row.castSucc).upperLeft (assembly.corners 0 row.succ).lowerLeft) :=
  perimeter.laws.left_eq

/-- Cache all four stitched perimeter sides from the exact retained assembly grids.

Each side combines its original side sums and neighboring corner chords. The four cached equalities preserve their mesh
indices and oriented endpoints. -/
@[expose] def
  build
  (assembly : ClippedAssembly mesh values) : Perimeter assembly :=
  ⟨sumFin (fun column => (assembly.sides column 0).bottom) +
      sumFin (fun column : Fin mesh.boundaryColumns =>
        edgeArea (assembly.corners column.castSucc 0).lowerRight (assembly.corners column.succ 0).lowerLeft),
    sumFin (fun row => (assembly.sides (Fin.last mesh.boundaryColumns) row).right) +
      sumFin (fun row : Fin mesh.boundaryRows =>
        edgeArea (assembly.corners (Fin.last mesh.boundaryColumns) row.castSucc).upperRight
          (assembly.corners (Fin.last mesh.boundaryColumns) row.succ).lowerRight),
    sumFin (fun column => (assembly.sides column (Fin.last mesh.boundaryRows)).top) +
      sumFin (fun column : Fin mesh.boundaryColumns =>
        edgeArea (assembly.corners column.castSucc (Fin.last mesh.boundaryRows)).upperRight
          (assembly.corners column.succ (Fin.last mesh.boundaryRows)).upperLeft),
    sumFin (fun row => (assembly.sides 0 row).left) +
      sumFin (fun row : Fin mesh.boundaryRows =>
        edgeArea (assembly.corners 0 row.castSucc).upperLeft (assembly.corners 0 row.succ).lowerLeft),
    ⟨rfl, rfl, rfl, rfl⟩⟩

open Purelib.Algebra in
open Purelib.Integration.Polynomial.Rectangle in
open Purelib.Curves.Hyperelliptic.Periods in
/-- The original assembly exterior equals the signed sum of its four retained stitched perimeter sides.

The side words retain their exact starts, finishes and joining chords. Their signed readings recover the assembly
exterior without changing its mesh owners. -/
theorem
  exterior_eq
  (perimeter : Perimeter assembly) :
    assembly.exterior = perimeter.bottom + perimeter.right - perimeter.top - perimeter.left := by
  rw [assembly.exterior_eq, perimeter.bottom_eq, perimeter.right_eq, perimeter.top_eq, perimeter.left_eq]
  unfold Boundary.Assembly.exteriorSides BilinearGridBoundary.exteriorJoins
  have horizontal := FiniteSum.Fin.sumFin_congr (fun column : Fin mesh.boundaryColumns => show
    edgeArea (assembly.corners column.succ (Fin.last mesh.boundaryRows)).upperLeft
        (assembly.corners column.castSucc (Fin.last mesh.boundaryRows)).upperRight -
      edgeArea (assembly.corners column.succ 0).lowerLeft (assembly.corners column.castSucc 0).lowerRight =
      edgeArea (assembly.corners column.castSucc 0).lowerRight (assembly.corners column.succ 0).lowerLeft -
        edgeArea (assembly.corners column.castSucc (Fin.last mesh.boundaryRows)).upperRight
          (assembly.corners column.succ (Fin.last mesh.boundaryRows)).upperLeft by
    simp only [edgeArea]
    ring1)
  rw [horizontal]
  simp only [FiniteSum.Fin.sumFin_sub]
  ring1

end Perimeter
end Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh.ClippedAssembly

end
