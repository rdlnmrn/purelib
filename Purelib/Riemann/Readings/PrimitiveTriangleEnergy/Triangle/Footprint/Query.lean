module

public import Purelib.Riemann.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
public import Purelib.RootIsolation.Power.MeshCoords.AtPoint
import Purelib.Approximation.Gaussian.Equivalence.Sampling

/-! # Same-sheet queries at an actual fine footprint anchor -/

namespace Purelib.Riemann.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft lowerLeft_inside)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (Coordinates)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates (PointQuery QueryAt preparePointQuery)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}
  {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree} {coarse : Mesh coarseBudget} {fine : Mesh fineBudget}
  {saved : PreparedTriangle primitive center radius epsilon reading} {extra : Nat}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra}

/-- Prepare the original coarse query on the selected sheet at the actual fine clipping anchor.

The stored column fixes the bounded fine row. Its original containment
proof places that same fine lower-left anchor in the coarse query's leaf.
-/
public def targetPointQuery (coarseCoordinates : Coordinates coarse) (fineCoordinates : Coordinates fine)
    (row : Fin coarseCoordinates.count) (sheet : Fin degree.value)
    (footprint : DescendantFootprint saved coarse fine extra depthRead (Fin.cast coarseCoordinates.count_eq row))
    (index : Fin footprint.1.val.length) :
    PointQuery coarseCoordinates row sheet
      (lowerLeft (fineCoordinates.leaf fine (targetRow footprint fineCoordinates index)).1.val) := by
  let leaf := (coarseCoordinates.leaf coarse row).1.val
  let point := lowerLeft (fineCoordinates.leaf fine (targetRow footprint fineCoordinates index)).1.val
  have atClip : point = lowerLeft (targetBox footprint index) :=
    congrArg lowerLeft (targetRow_box footprint fineCoordinates index)
  have inside : leaf.Contains point := (congrArg leaf.Contains atClip).mpr
    ((targetBox_refines footprint index).contains (lowerLeft_inside (targetBox footprint index)))
  exact preparePointQuery coarseCoordinates row sheet point inside

/-- The original coarse point query and the selected fine anchor query read the same physical sheet.

The comparison uses the retained target move, both query programs and
their exact lower-left samples.
-/
public def targetPointQuery_same_sheet {coarseCoordinates : Coordinates coarse}
    {fineCoordinates : Coordinates fine} {row : Fin coarseCoordinates.count} {sheet : Fin degree.value}
    (footprint : DescendantFootprint saved coarse fine extra depthRead (Fin.cast coarseCoordinates.count_eq row))
    (index : Fin footprint.1.val.length) :
    let child := targetRow footprint fineCoordinates index
    let move := targetMove coarseCoordinates fineCoordinates row footprint index
    let point := lowerLeft (fineCoordinates.leaf fine child).1.val
    ∀ (original : PointQuery coarseCoordinates row sheet point)
      {half : Fin 2} {outer inner : Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
      (query : QueryAt fineBudget fine fineCoordinates (child, move.targetIndex sheet, half)
        outer inner outerUnit innerUnit) (_atAnchor : query.input.sample 0 = point),
      Equivalent original.query.val.geometric.toApproximation query.geometric.toApproximation := by
  intro child move point original half outer inner outerUnit innerUnit query atAnchor
  let old := original.query.val
  let named := QueryAt.anchorEquivalent move old query original.query.property atAnchor
  exact (Equivalent.toNamed_sampling old.geometric.toApproximation).symm.trans
    (Equivalent.trans named (Equivalent.toNamed_sampling query.geometric.toApproximation))

end Purelib.Riemann.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
