module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Closed actual power-root circuits over computed cleared-cell leaves

Four cached corner fibres use the original cell's same preparation budget.
Its computed leaf bound constructs every actual local move, and derivative
uniqueness proves closure for each original sheet label.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {leaf : Box}

/-- Read the same original-cell containment of each computed leaf point. -/
theorem leaf_contains (budget : Budget cell clearance degree)
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) {point : Gaussian.Basic.Canonical}
    (inside : leaf.Contains point) : cell.box.Contains point :=
  (PreparedBoxPartitions.cells_refine budget.depth cell.box member).contains inside

set_option genInjectivity false in
/-- Four materialized original corner fibres and their actual closed counterclockwise local transports.

The original budget, leaf and its subdivision membership remain indices.
Every move uses those exact stored corner frames; the final move reuses
the same original lower-left fibre as its target.
-/
structure Corners (budget : Budget cell clearance degree) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) : Type 1 where
  /-- The same original lower-left corner fibre with its complete prepared frame. -/
  lowerLeft : Fibre budget (Corners.lowerLeft leaf) (budget.leaf_contains member (Corners.lowerLeft_inside leaf))
  /-- The same original lower-right corner fibre with its complete prepared frame. -/
  lowerRight : Fibre budget (Corners.lowerRight leaf) (budget.leaf_contains member (Corners.lowerRight_inside leaf))
  /-- The same original upper-right corner fibre with its complete prepared frame. -/
  upperRight : Fibre budget (Corners.upperRight leaf) (budget.leaf_contains member (Corners.upperRight_inside leaf))
  /-- The same original upper-left corner fibre with its complete prepared frame. -/
  upperLeft : Fibre budget (Corners.upperLeft leaf) (budget.leaf_contains member (Corners.upperLeft_inside leaf))
  /-- The actual retained bottom-side transport on the original corner frames. -/
  bottom : Move lowerLeft.frame lowerRight.frame
  /-- The actual retained right-side transport on the original corner frames. -/
  right : Move lowerRight.frame upperRight.frame
  /-- The actual retained top-side transport on the original corner frames. -/
  top : Move upperRight.frame upperLeft.frame
  /-- The actual retained left-side transport back to the same original lower-left frame. -/
  left : Move upperLeft.frame lowerLeft.frame

constructive_injectivity Corners

namespace Corners

variable {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}

/-- Four cached fibres construct their actual leaf-side transports without supplied movement proofs. -/
@[expose] def ofFibres (budget : Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box)
    (lowerLeft : Fibre budget (Box.Gaussian.Corners.lowerLeft leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf)))
    (lowerRight : Fibre budget (Box.Gaussian.Corners.lowerRight leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf)))
    (upperRight : Fibre budget (Box.Gaussian.Corners.upperRight leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf)))
    (upperLeft : Fibre budget (Box.Gaussian.Corners.upperLeft leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.upperLeft_inside leaf))) : Corners budget leaf member := by
  let bottom := Move.ofFrames atLeastTwo lowerLeft.frame lowerRight.frame lowerLeft.separated (fun index => by
    rewrite [lowerLeft.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.lowerLeft_inside leaf)
      (Box.Gaussian.Corners.lowerRight_inside leaf))
  let right := Move.ofFrames atLeastTwo lowerRight.frame upperRight.frame lowerRight.separated (fun index => by
    rewrite [lowerRight.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.lowerRight_inside leaf)
      (Box.Gaussian.Corners.upperRight_inside leaf))
  let top := Move.ofFrames atLeastTwo upperRight.frame upperLeft.frame upperRight.separated (fun index => by
    rewrite [upperRight.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.upperRight_inside leaf)
      (Box.Gaussian.Corners.upperLeft_inside leaf))
  let left := Move.ofFrames atLeastTwo upperLeft.frame lowerLeft.frame upperLeft.separated (fun index => by
    rewrite [upperLeft.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.upperLeft_inside leaf)
      (Box.Gaussian.Corners.lowerLeft_inside leaf))
  exact ⟨lowerLeft, lowerRight, upperRight, upperLeft, bottom, right, top, left⟩

/-- Materialize the original corner fibres once and construct their actual finite counterclockwise transports. -/
def ofLeaf (budget : Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) : Corners budget leaf member :=
  let lowerLeft := budget.fibreAt (Box.Gaussian.Corners.lowerLeft leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf)) atLeastTwo
  let lowerRight := budget.fibreAt (Box.Gaussian.Corners.lowerRight leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf)) atLeastTwo
  let upperRight := budget.fibreAt (Box.Gaussian.Corners.upperRight leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf)) atLeastTwo
  let upperLeft := budget.fibreAt (Box.Gaussian.Corners.upperLeft leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.upperLeft_inside leaf)) atLeastTwo
  ofFibres budget atLeastTwo member lowerLeft lowerRight upperRight upperLeft

/-- The actual computed leaf circuit returns every same original lower-left sheet label. -/
theorem closed (corners : Corners budget leaf member) (index : Fin degree.value) :
    corners.left.targetIndex (corners.top.targetIndex (corners.right.targetIndex (corners.bottom.targetIndex index))) =
      index :=
  Preparation.Budget.FibreAt.four_move_return corners.lowerLeft corners.lowerRight corners.upperRight corners.upperLeft
    corners.bottom corners.right corners.top corners.left index

end Corners

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
