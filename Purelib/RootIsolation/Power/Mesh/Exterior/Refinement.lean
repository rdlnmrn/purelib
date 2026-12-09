module

public import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Refinement
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices

/-! The actual refined exterior entries and stored sheet paths read the
same complete ordered descendants of the original rectangle. Both signed
reversal levels retain their original coordinate occurrences. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

namespace Exterior

/-- The actual fine signed entries read the complete ordered descendant word of the original rectangle.

The supplied original mesh is refined at its actual old depth plus the
extra depth. Every selected fine entry stays in the supplied fine bank;
only its geometric key is read. Reversed sides retain both reversal levels.
-/
public theorem entries_keys_refinement
    (original : Mesh budget) (extra : Nat)
    {fineBank : EdgeBank (original.withDepthFloor (budget.depth + extra))}
    (exterior : Exterior fineBank) :
    exterior.entries.map (fun selected => signedKey selected.1 selected.2) =
      (PreparedBoxBoundary.horizontalEdges budget.depth cell.box.xLower cell.box.xUpper cell.box.yLower).flatMap
        (fun edge => PreparedBoxBoundary.horizontalEdges extra edge.1.re edge.2.re edge.1.im) ++
      ((PreparedBoxBoundary.verticalEdges budget.depth cell.box.xUpper cell.box.yLower cell.box.yUpper).flatMap
        (fun edge => PreparedBoxBoundary.verticalEdges extra edge.1.re edge.1.im edge.2.im) ++
      ((PreparedBoxBoundary.horizontalEdges budget.depth
        cell.box.xLower cell.box.xUpper cell.box.yUpper).reverse.flatMap
        (fun edge => PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.horizontalEdges extra edge.1.re edge.2.re edge.1.im)) ++
      (PreparedBoxBoundary.verticalEdges budget.depth cell.box.xLower cell.box.yLower cell.box.yUpper).reverse.flatMap
        (fun edge => PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.verticalEdges extra edge.1.re edge.1.im edge.2.im)))) := by
  have depthEq := budget.withDepthFloor_depth_of_le (budget.depth + extra) (Nat.le_add_right _ _)
  exact (exterior.entries_keys.trans
    (congrArg (fun depth => PreparedBoxBoundary.boundaryEdges depth cell.box) depthEq)).trans
      (PreparedBoxBoundary.boundaryEdges_add budget.depth extra cell.box)

/-- Every actual fine sheet path reads the same ordered descendants with their original signed side grouping.

Both the original mesh and actual retained fine exterior are supplied
values. The coordinate reading keeps every fine indexed edge in order;
no matching equality is substituted for geometric word equality.
-/
public theorem paths_coordinates_refinement
    (original : Mesh budget) (extra : Nat)
    {fineBank : EdgeBank (original.withDepthFloor (budget.depth + extra))}
    (exterior : Exterior fineBank) (sheet : Fin degree.value) :
    (exterior.paths sheet).map
      (fun edge => ((original.withDepthFloor (budget.depth + extra)).vertices.coordinate edge.start,
        (original.withDepthFloor (budget.depth + extra)).vertices.coordinate edge.finish)) =
      (PreparedBoxBoundary.horizontalEdges budget.depth cell.box.xLower cell.box.xUpper cell.box.yLower).flatMap
        (fun edge => PreparedBoxBoundary.horizontalEdges extra edge.1.re edge.2.re edge.1.im) ++
      ((PreparedBoxBoundary.verticalEdges budget.depth cell.box.xUpper cell.box.yLower cell.box.yUpper).flatMap
        (fun edge => PreparedBoxBoundary.verticalEdges extra edge.1.re edge.1.im edge.2.im) ++
      ((PreparedBoxBoundary.horizontalEdges budget.depth
        cell.box.xLower cell.box.xUpper cell.box.yUpper).reverse.flatMap
        (fun edge => PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.horizontalEdges extra edge.1.re edge.2.re edge.1.im)) ++
      (PreparedBoxBoundary.verticalEdges budget.depth cell.box.xLower cell.box.yLower cell.box.yUpper).reverse.flatMap
        (fun edge => PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.verticalEdges extra edge.1.re edge.1.im edge.2.im)))) := by
  have depthEq := budget.withDepthFloor_depth_of_le (budget.depth + extra) (Nat.le_add_right _ _)
  exact ((exterior.paths_coordinates sheet).trans
    (congrArg (fun depth => PreparedBoxBoundary.boundaryEdges depth cell.box) depthEq)).trans
      (PreparedBoxBoundary.boundaryEdges_add budget.depth extra cell.box)

end Exterior

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
