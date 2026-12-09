module

public import Purelib.RootIsolation.Power.MeshCoords.RefinedAnchor
public import Purelib.RootIsolation.Power.MeshCoords.AtPoint
import Purelib.Approximation.Gaussian.Equivalence.Sampling

/-! # Compare the actual root queries at a native fine leaf anchor -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame (Move)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree}
  {coarseMesh : Mesh coarseBudget} {fineMesh : Mesh fineBudget}

set_option cleanup.letToHave false in
/-- Read the original coarse sheet at the actual fine model anchor and compare those two queries.

The move is the supplied retained value on the original corner frames.
The fine query is the supplied original bank entry at the selected fine
sheet. Only the coarse point query is prepared, once, at the fine point.
-/
public def compareDescendantAnchor (coarse : Coordinates coarseMesh) (fine : Coordinates fineMesh)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra)
    (row : Fin coarse.count) (child : Fin (4 ^ extra)) (sheet : Fin degree.value)
    (move : Move (coarse.leaf coarseMesh row).2.corners.lowerLeft.frame
      (fine.leaf fineMesh (descendantRow coarse fine extra depthRead row child)).2.corners.lowerLeft.frame)
    {outerUnit innerUnit : (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1}
    (fineQuery : QueryAt fineBudget fineMesh fine (descendantRow coarse fine extra depthRead row child,
      move.targetIndex sheet, 0) 0 0 outerUnit innerUnit) :
    let fineRow := descendantRow coarse fine extra depthRead row child
    let point := Box.Gaussian.Corners.lowerLeft (fine.leaf fineMesh fineRow).1.val
    (original : PointQuery coarse row sheet point) ×
      Equivalent original.query.val.geometric.toApproximation fineQuery.geometric.toApproximation := by
  let fineRow := descendantRow coarse fine extra depthRead row child
  let point := Box.Gaussian.Corners.lowerLeft (fine.leaf fineMesh fineRow).1.val
  let original : PointQuery coarse row sheet point :=
    preparePointQuery coarse row sheet point (descendantAnchor_inside coarse fine extra depthRead row child)
  let compared := QueryAt.anchorEquivalent move original.query.val fineQuery original.query.property
    (fineQuery.input_at_anchor 0)
  let coarseOutput := original.query.val.geometric.toApproximation
  let fineOutput := fineQuery.geometric.toApproximation
  exact ⟨original, (Equivalent.toNamed_sampling coarseOutput).symm.trans
    (Equivalent.trans compared (Equivalent.toNamed_sampling fineOutput))⟩

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
