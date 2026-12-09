module

import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Counts
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Punctures
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation.Readings
import Purelib.Polynomial.Geometry.Grid.DyadicVertices.Cartesian
import Purelib.Data.List.Flatten
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.Ring.Int
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Absolute Euler counts of the original punctured fine mesh

The full Cartesian fine grid loses only the strict interior vertices of
each original branch hole. The retained face and signed boundary counts
then identify the ordinary active lifted Euler count.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Int
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.RootIsolation

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes} {assembly : Incidence meshes}
  {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors} {prepared : assembly.BoundaryPreparation sides}
  {holeNeighbors : faces.HoleNeighborBank} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

/-- The original square dyadic leaf count is the product of the two original axis widths. -/
private theorem dyadic_leaf_count (depth : Nat) : 4 ^ depth = 2 ^ depth * 2 ^ depth := by
  induction depth with
  | zero => rfl
  | succ depth previous =>
      calc
        4 ^ (depth + 1) = (2 ^ depth * 2 ^ depth) * 4 :=
          (Nat.pow_succ _ _).trans (congrArg (· * 4) previous)
        _ = (2 ^ depth * 2) * (2 ^ depth * 2) := by ring1
        _ = 2 ^ (depth + 1) * 2 ^ (depth + 1) :=
          congrArg₂ Nat.mul (Nat.pow_succ _ _).symm (Nat.pow_succ _ _).symm

/-- The signed twice-Euler expression follows from the original Cartesian, excision and side counts. -/
private theorem base_euler_scalar (used perimeter triangles regular holes horizontal vertical width interior : Int)
    (steps : interior + 1 = width) (cells : regular + holes = horizontal * vertical)
    (points : used + holes * (interior * interior) = (horizontal * width + 1) * (vertical * width + 1))
    (faces : triangles = regular * ((width * width) * 2))
    (edges : perimeter = 2 * (horizontal + vertical) * width + holes * (4 * width)) :
    2 * used - perimeter - triangles = 2 * (1 - holes) := by
  have occupied : used = (horizontal * width + 1) * (vertical * width + 1) - holes * (interior * interior) := by
    omega0
  have remaining : regular = horizontal * vertical - holes := by omega0
  have inside : interior = width - 1 := by omega0
  rewrite [occupied, faces, edges, remaining, inside]
  ring1

/-- The exact original base inventories have twice Euler count equal to twice one minus the number of holes.

The full Cartesian support comes from all retained grid cells. Each
actual deleted cell loses only its strict dyadic interior, and the open
perimeter counts the retained frame and original hole words.
-/
theorem base_eulerNumerator_eq (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (saved : prepared.FrameSources frame walk) :
    2 * (refined.baseCoordinates.length : Int) - (prepared.baseBoundarySources.length : Int) -
      (refined.baseFaceCount : Int) = 2 * (1 - (faces.holes.length : Int)) := by
  let width : Nat := 2 ^ chosenDepth
  let interior := width - 1
  let horizontal := bank.grid.xIntervals.length
  let vertical := bank.grid.yIntervals.length
  have horizontalPositive : 0 < horizontal := List.length_pos_of_mem saved.endpoints.1.member
  have verticalPositive : 0 < vertical := List.length_pos_of_mem saved.endpoints.2.2.1.member
  have widthPositive : 0 < width := Nat.pow_pos (by decide)
  have steps : interior + 1 = width := Nat.sub_add_cancel widthPositive
  have cellsCount : faces.regulars.length + faces.holes.length = horizontal * vertical :=
    faces.length_eq.trans (Flatten.flatMap_map_length _ _ _)
  have verticesCount :
      refined.baseCoordinates.length + faces.holes.length * (interior * interior) =
        (horizontal * width + 1) * (vertical * width + 1) :=
    (refined.baseCoordinates_add_removed boundaries).trans
      (bank.grid.dyadicVertices_length chosenDepth horizontalPositive verticalPositive)
  have square : 4 ^ chosenDepth = width * width := dyadic_leaf_count chosenDepth
  have faceCount : refined.baseFaceCount = faces.regulars.length * ((width * width) * 2) :=
    refined.baseFaceCount_eq.trans (congrArg (fun leaves => faces.regulars.length * (leaves * 2)) square)
  have perimeterCount : prepared.baseBoundarySources.length =
      2 * (horizontal + vertical) * width + faces.holes.length * (4 * width) :=
    prepared.baseBoundarySources_length boundaries saved
  exact base_euler_scalar refined.baseCoordinates.length prepared.baseBoundarySources.length refined.baseFaceCount
    faces.regulars.length faces.holes.length horizontal vertical width interior
    (congrArg Int.ofNat steps) (congrArg Int.ofNat cellsCount) (congrArg Int.ofNat verticesCount)
    (congrArg Int.ofNat faceCount) (congrArg Int.ofNat perimeterCount)

/-- The actual punctured base triangulation has Euler characteristic one minus its original hole count.

The same computed base incidence provides its original Euler count.
Its exact residual boundary has the same signed base source count,
so the dyadic coordinate, face and perimeter censuses apply literally.
-/
theorem baseEulerCharacteristic_eq (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (saved : prepared.FrameSources frame walk) :
    refined.baseTriangulation.triangulation.eulerCharacteristic = 1 - (faces.holes.length : Int) := by
  have boundaryRead := congrArg (fun count : Nat =>
    2 * (refined.baseCoordinates.length : Int) - (count : Int) - (refined.baseFaceCount : Int))
    prepared.baseBoundary_length
  have twice := refined.twice_baseEulerCharacteristic.trans
    (boundaryRead.trans (base_eulerNumerator_eq boundaries saved))
  exact Arithmetic.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) twice

/-- The active ordinary fine lift has Euler count equal to the degree times one minus the actual hole count.

The original geometric vertices are the active labels of its actual fine
face table. The boundary, internal edges, and faces use those same
original certified incidence lists with their occurrence multiplicities.
-/
theorem ordinary_activeEuler_eq (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (saved : prepared.FrameSources frame walk) (active : assembly.triangulation.ActiveVertices) :
    (active.labels.length : Int) -
      ((assembly.triangulation.boundary.length + assembly.triangulation.internalEdges.length : Nat) : Int) +
      (assembly.count : Int) = (degree.value : Int) * (1 - (faces.holes.length : Int)) := by
  exact (prepared.activeEuler_eq_base active).trans
    (congrArg ((degree.value : Int) * ·) (baseEulerCharacteristic_eq boundaries saved))

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
