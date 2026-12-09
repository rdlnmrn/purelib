module

public import Purelib.RootIsolation.Power.Mesh
public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # The two original triangle reference energies of a retained lifted rectangle -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- The original two same-sheet affine references read one lower-left density times the actual box area.

Both native face indices are retained. Their first coordinates read the
same corner and their areas are the two oriented halves of that box.
-/
public theorem paired_affine_reference (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) (coefficient : CoefficientPolynomial) :
    let retained := coordinates.leaf mesh row
    let reference (half : Fin 2) :=
      let native := mesh.triangulation.faces (encode mesh coordinates (row, sheet, half))
      mesh.vertices.triangleArea native * normSq (coefficient.eval (mesh.vertices.coordinate native.first))
    reference 0 + reference 1 =
      Box.Content.boxContent retained.1.val *
        normSq (coefficient.eval (Box.Gaussian.Corners.lowerLeft retained.1.val)) := by
  let retained := coordinates.leaf mesh row
  let quad := retained.2.quadrilateralAt sheet
  let native (half : Fin 2) := mesh.triangulation.faces (encode mesh coordinates (row, sheet, half))
  let doubled := Box.Content.boxContent retained.1.val
  have quadRead := retained.2.quadrilateralAt_eq sheet
  have first : native 0 = quad.firstTriangle :=
    (face_encode mesh coordinates (row, sheet, 0)).trans quad.face_zero
  have last : native 1 = quad.secondTriangle :=
    (face_encode mesh coordinates (row, sheet, 1)).trans quad.face_one
  have reference (triangle : OrientedTriangle mesh.vertices.count) :
      mesh.vertices.coordinate triangle.first =
        mesh.vertices.coordinate quad.first →
      mesh.vertices.triangleArea triangle = doubled / 2 →
      mesh.vertices.triangleArea triangle * normSq (coefficient.eval (mesh.vertices.coordinate triangle.first)) =
        doubled / 2 * normSq (coefficient.eval (Box.Gaussian.Corners.lowerLeft retained.1.val)) := by
    intro corner area
    have lowerLeft := (congrArg (fun current : IndexedQuadrilateral mesh.vertices.count =>
      mesh.vertices.coordinate current.first) quadRead).trans
      (mesh.vertices.quadrilateral_coordinates retained.2.corners sheet).1
    exact congrArg₂ (· * ·) area (congrArg (fun point => normSq (coefficient.eval point)) (corner.trans lowerLeft))
  have firstArea := (congrArg mesh.vertices.triangleArea first).trans
    ((congrArg (fun current : IndexedQuadrilateral mesh.vertices.count =>
      mesh.vertices.triangleArea current.firstTriangle) quadRead).trans
      (mesh.vertices.firstTriangle_area retained.2.corners sheet))
  have lastArea := (congrArg mesh.vertices.triangleArea last).trans
    ((congrArg (fun current : IndexedQuadrilateral mesh.vertices.count =>
      mesh.vertices.triangleArea current.secondTriangle) quadRead).trans
      (mesh.vertices.secondTriangle_area retained.2.corners sheet))
  have firstReference := reference (native 0)
    (congrArg (fun triangle : OrientedTriangle mesh.vertices.count => mesh.vertices.coordinate triangle.first) first)
    firstArea
  have lastReference := reference (native 1)
    (congrArg (fun triangle : OrientedTriangle mesh.vertices.count => mesh.vertices.coordinate triangle.first) last)
    lastArea
  let density := normSq (coefficient.eval (Box.Gaussian.Corners.lowerLeft retained.1.val))
  have halves : doubled / 2 + doubled / 2 = doubled :=
    (show doubled / 2 + doubled / 2 = (doubled / 2) * 2 by ring1).trans
      (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  exact (congrArg₂ (· + ·) firstReference lastReference).trans
    ((show (doubled / 2) * density + (doubled / 2) * density =
      (doubled / 2 + doubled / 2) * density by ring1).trans (congrArg (· * density) halves))

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
