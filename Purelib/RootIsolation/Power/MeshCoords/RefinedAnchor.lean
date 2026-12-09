module

public import Purelib.RootIsolation.Power.MeshCoords.Anchor
public import Purelib.RootIsolation.Power.Mesh.Refinement.LeafBoxes
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

/-! # Read the same sheet at the lower-left of an actual native descendant -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells cells_refine cells_length)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree}
  {coarseMesh : Mesh coarseBudget} {fineMesh : Mesh fineBudget}

/-- Address the original bounded dyadic descendant in the actual fine coordinate bank. -/
@[expose] public def descendantRow (coarse : Coordinates coarseMesh) (fine : Coordinates fineMesh)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra)
    (row : Fin coarse.count) (child : Fin (4 ^ extra)) : Fin fine.count :=
  Fin.cast fine.count_eq.symm (coarseMesh.descendantLeaf fineMesh extra depthRead (Fin.cast coarse.count_eq row) child)

/-- The fine cached corner at an original dyadic child lies in its actual coarse leaf. -/
public theorem descendantAnchor_inside (coarse : Coordinates coarseMesh) (fine : Coordinates fineMesh)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra)
    (row : Fin coarse.count) (child : Fin (4 ^ extra)) :
    (coarse.leaf coarseMesh row).1.val.Contains (Box.Gaussian.Corners.lowerLeft
      (fine.leaf fineMesh (descendantRow coarse fine extra depthRead row child)).1.val) := by
  let parent := (coarse.leaf coarseMesh row).1.val
  let fineRow := descendantRow coarse fine extra depthRead row child
  let box := (fine.leaf fineMesh fineRow).1.val
  let targets := cells extra parent
  have bound : child.val < targets.length := (cells_length extra parent).symm ▸ child.isLt
  have read : box = targets[child.val]'bound :=
    coarseMesh.descendantLeaf_box fineMesh extra depthRead (Fin.cast coarse.count_eq row) child
  have refines : box.Refines parent := read ▸ cells_refine extra parent (List.getElem_mem bound)
  exact refines.contains (Box.Gaussian.Corners.lowerLeft_inside box)

/-- Select the actual physical sheet of the saved coarse sheet in one native descendant.

The two coordinates banks still name their original retained meshes.
The continuation is computed once and consumes the original coarse leaf
bound, including when the fine anchor equals the coarse anchor.
-/
public def descendantAnchorMove (coarse : Coordinates coarseMesh) (fine : Coordinates fineMesh)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra)
    (row : Fin coarse.count) (child : Fin (4 ^ extra)) :
    Move (coarse.leaf coarseMesh row).2.corners.lowerLeft.frame
      (fine.leaf fineMesh (descendantRow coarse fine extra depthRead row child)).2.corners.lowerLeft.frame :=
  anchorMove coarse fine row (descendantRow coarse fine extra depthRead row child)
    (descendantAnchor_inside coarse fine extra depthRead row child)

namespace QueryAt

/-- The actual first-half face query at zero clocks reads its original retained lower-left corner. -/
public theorem input_at_anchor {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {coordinates : Coordinates mesh} {row : Fin coordinates.count} {sheet : Fin degree.value}
    {outerUnit innerUnit : (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1}
    (query : QueryAt budget mesh coordinates (row, sheet, 0) 0 0 outerUnit innerUnit) (stage : Nat) :
    query.input.sample stage = Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh row).1.val := by
  let saved := coordinates.leaf mesh row
  let quad := saved.2.quadrilateralAt sheet
  have first : mesh.vertices.coordinate quad.first = Box.Gaussian.Corners.lowerLeft saved.1.val :=
    (congrArg (fun value : IndexedQuadrilateral mesh.vertices.count => mesh.vertices.coordinate value.first)
      (saved.2.quadrilateralAt_eq sheet)).trans
      (mesh.vertices.quadrilateral_coordinates saved.2.corners sheet).1
  have origin :
      Faces.point mesh.vertices saved.2 sheet 0 0 0 = mesh.vertices.coordinate quad.first := by
    change Affine.Triangle.point (mesh.vertices.coordinate quad.first) (mesh.vertices.coordinate quad.second)
      (mesh.vertices.coordinate quad.third) 0 0 = _
    exact Affine.line_zero _ _
  exact (query.input_sample stage).trans (origin.trans first)

end QueryAt

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
