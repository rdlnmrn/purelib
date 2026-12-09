module

public import Purelib.Riemann.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.AffineDensity
public import Purelib.RootIsolation.Power.MeshCoords.RefinedAnchor
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.List.Map

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # The actual coarse sheet at each saved fine clipping occurrence -/

namespace Purelib.Riemann.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft lowerLeft_inside)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells cells_refine cells_diagonalSq)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (Coordinates)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}
  {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree} {coarse : Mesh coarseBudget} {fine : Mesh fineBudget}
  {saved : PreparedTriangle primitive center radius epsilon reading} {extra : Nat}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra}

/-- The original stored clipping column addresses a row in the actual fine coordinate bank. -/
@[expose] public def targetRow {parent : Fin coarse.leaves.length}
    (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (coordinates : Coordinates fine) (index : Fin footprint.1.val.length) : Fin coordinates.count :=
  Fin.cast coordinates.count_eq.symm (footprint.1.val[index.val]'index.isLt)

/-- The leaf at the stored clipping column is the same actual native rectangle. -/
public theorem targetRow_box {parent : Fin coarse.leaves.length}
    (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (coordinates : Coordinates fine) (index : Fin footprint.1.val.length) :
    (coordinates.leaf fine (targetRow footprint coordinates index)).1.val = targetBox footprint index :=
  rfl

/-- Each stored clipping column is one of the original dyadic descendants. -/
public theorem targetBox_mem {parent : Fin coarse.leaves.length}
    (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) :
    (targetBox footprint index) ∈ cells extra (coarse.leaves[parent.val]'parent.isLt).1.val := by
  let leaf := footprint.1.val[index.val]'index.isLt
  let images (position : Fin fine.leaves.length) := (fine.leaves[position.val]'position.isLt).1.val
  let parentBox := (coarse.leaves[parent.val]'parent.isLt).1.val
  have member : leaf ∈ footprint.1.val := List.getElem_mem index.isLt
  have read := coarse.descendantLeafBoxes_eq fine extra depthRead parent
  have targets : (footprint.1.val.map images) = cells extra parentBox :=
    (congrArg (fun leaves => leaves.map images) footprint.1.property).trans read
  exact targets ▸ Map.mem_map_of_mem (f := images) member

/-- Each stored clipping column's actual fine leaf refines the same original coarse leaf. -/
public theorem targetBox_refines {parent : Fin coarse.leaves.length}
    (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) :
    (targetBox footprint index).Refines (coarse.leaves[parent.val]'parent.isLt).1.val :=
  cells_refine extra _ (targetBox_mem footprint index)

/-- The actual clipping column has its original coarse box's quarter-radius squared diagonal. -/
public theorem targetBox_diagonalSq {parent : Fin coarse.leaves.length}
    (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) :
    (targetBox footprint index).diagonalSq = quarterRadius
      (coarse.leaves[parent.val]'parent.isLt).1.val.diagonalSq extra :=
  cells_diagonalSq extra _ (targetBox_mem footprint index)

/-- Select one continuation from the original coarse anchor to a saved clipping column's actual fine anchor.

The stored footprint fixes the bounded fine row. The selected root label
comes from the original coarse frame's move on the two retained fibres.
-/
public def targetMove (coarseCoordinates : Coordinates coarse) (fineCoordinates : Coordinates fine)
    (row : Fin coarseCoordinates.count)
    (footprint : DescendantFootprint saved coarse fine extra depthRead (Fin.cast coarseCoordinates.count_eq row))
    (index : Fin footprint.1.val.length) :
    Move (coarseCoordinates.leaf coarse row).2.corners.lowerLeft.frame
      (fineCoordinates.leaf fine (targetRow footprint fineCoordinates index)).2.corners.lowerLeft.frame := by
  let child := targetRow footprint fineCoordinates index
  have read := targetRow_box footprint fineCoordinates index
  have refinement := targetBox_refines footprint index
  have inside : (coarseCoordinates.leaf coarse row).1.val.Contains
      (lowerLeft (fineCoordinates.leaf fine child).1.val) :=
    (congrArg (fun current => (coarseCoordinates.leaf coarse row).1.val.Contains (lowerLeft current)) read).mpr
      (refinement.contains (lowerLeft_inside (targetBox footprint index)))
  exact Coordinates.anchorMove coarseCoordinates fineCoordinates row child inside

end Purelib.Riemann.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
