module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Subtraction

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Repeated geometric refinement of the same retained ordinary mesh

The target floor is paid by the original numerical budget. Successive
budget changes compose, while actual mesh refinement continues to consume
the saved input mesh and its complete vertex cache. The statements about
transport compare the actual finer bank with the same saved coarse bank.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Approximation.Rational
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}

/-- Two increasing depth floors retain the same original budget at the larger floor.

Only the stored depth and its proof of payment change. The original source,
complete numerical preparation and slope remain the same saved values.
This budget equality makes no claim that freshly constructed meshes have
the same cached fibres as a refinement of an already saved mesh.
-/
theorem withDepthFloor_comp (budget : Budget cell clearance degree) (first last : Nat)
    (ordered : first ≤ last) :
    (budget.withDepthFloor first).withDepthFloor last = budget.withDepthFloor last := by
  have maximum : max (max budget.depth first) last = max budget.depth last := by
    rewrite [Nat.Order.max_eq_natMax, Nat.Order.max_eq_natMax, Nat.Order.max_eq_natMax]
    exact Nat.le_antisymm
      (Nat.Order.max_le
        (Nat.Order.max_le (Nat.Order.le_max_left _ _)
          (ordered.trans (Nat.Order.le_max_right _ _)))
        (Nat.Order.le_max_right _ _))
      (Nat.Order.max_le
        ((Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_left _ _))
        (Nat.Order.le_max_right _ _))
  let rebuild (depth : Nat)
      (paid : quarterRadius (budget.baseLipschitz * cell.box.diagonalSq) depth <
        min budget.data.bound (budget.data.coordinateRadius ^ 2)) : Budget cell clearance degree :=
    { budget with depth := depth, depthPaid := paid }
  have same : ∀ {left right : Nat} (equal : left = right) (leftPaid rightPaid),
      rebuild left leftPaid = rebuild right rightPaid := by
    intro left right equal leftPaid rightPaid
    cases equal
    rfl
  exact same maximum _ _

namespace Mesh.EdgeBank

variable {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- An actual finer horizontal exterior preserves the saved coarse action at any paid floor. -/
theorem horizontal_exterior_at_floor (bank : EdgeBank mesh) (floor : Nat)
    (paid : budget.depth ≤ floor) (fine : EdgeBank (mesh.withDepthFloor floor))
    (top : Bool) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision fine.horizontal floor cell.box.xLower cell.box.xUpper
      (if top then cell.box.yUpper else cell.box.yLower)).forward sheet =
      (Transport.horizontalSubdivision bank.horizontal budget.depth cell.box.xLower cell.box.xUpper
        (if top then cell.box.yUpper else cell.box.yLower)).forward sheet := by
  let extra := floor - budget.depth
  have same : budget.depth + extra = floor := Nat.Subtraction.add_sub_of_le paid
  exact Eq.ndrec
    (motive := fun chosen => ∀ finer : EdgeBank (mesh.withDepthFloor chosen),
      (Transport.horizontalSubdivision finer.horizontal chosen cell.box.xLower cell.box.xUpper
        (if top then cell.box.yUpper else cell.box.yLower)).forward sheet =
        (Transport.horizontalSubdivision bank.horizontal budget.depth cell.box.xLower cell.box.xUpper
          (if top then cell.box.yUpper else cell.box.yLower)).forward sheet)
    (fun finer => bank.horizontal_exterior_refinement extra finer top sheet) same fine

/-- An actual finer vertical exterior preserves the saved coarse action at any paid floor. -/
theorem vertical_exterior_at_floor (bank : EdgeBank mesh) (floor : Nat)
    (paid : budget.depth ≤ floor) (fine : EdgeBank (mesh.withDepthFloor floor))
    (right : Bool) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision fine.vertical floor (if right then cell.box.xUpper else cell.box.xLower)
      cell.box.yLower cell.box.yUpper).forward sheet =
      (Transport.verticalSubdivision bank.vertical budget.depth
        (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet := by
  let extra := floor - budget.depth
  have same : budget.depth + extra = floor := Nat.Subtraction.add_sub_of_le paid
  exact Eq.ndrec
    (motive := fun chosen => ∀ finer : EdgeBank (mesh.withDepthFloor chosen),
      (Transport.verticalSubdivision finer.vertical chosen (if right then cell.box.xUpper else cell.box.xLower)
        cell.box.yLower cell.box.yUpper).forward sheet =
        (Transport.verticalSubdivision bank.vertical budget.depth
          (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet)
    (fun finer => bank.vertical_exterior_refinement extra finer right sheet) same fine

/-- An actual finer complete exterior preserves the saved coarse action at any paid floor. -/
theorem boundary_at_floor (bank : EdgeBank mesh) (floor : Nat)
    (paid : budget.depth ≤ floor) (fine : EdgeBank (mesh.withDepthFloor floor))
    (sheet : Fin degree.value) : fine.boundary.forward sheet = bank.boundary.forward sheet := by
  let extra := floor - budget.depth
  have same : budget.depth + extra = floor := Nat.Subtraction.add_sub_of_le paid
  exact Eq.ndrec
    (motive := fun chosen => ∀ finer : EdgeBank (mesh.withDepthFloor chosen),
      finer.boundary.forward sheet = bank.boundary.forward sheet)
    (fun finer => bank.boundary_refinement extra finer sheet) same fine

/-- An old retained horizontal leaf side has the same action through its complete finer ordered word.

The original depth identity transports the same old leaf membership. The
actual finer bank belongs to the geometric refinement of the supplied
saved mesh; no fresh source mesh or endpoint classification is selected.
-/
theorem horizontal_at_depth (bank : EdgeBank mesh) (originalDepth floor : Nat)
    (sourceDepth : budget.depth = originalDepth) (paid : originalDepth ≤ floor)
    (fine : EdgeBank (mesh.withDepthFloor floor)) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells originalDepth cell.box)
    (top : Bool) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision fine.horizontal (floor - originalDepth) leaf.xLower leaf.xUpper
      (if top then leaf.yUpper else leaf.yLower)).forward sheet =
      (bank.horizontal leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet := by
  let extra := floor - originalDepth
  have same : budget.depth + extra = floor :=
    (congrArg (fun depth => depth + extra) sourceDepth).trans (Nat.Subtraction.add_sub_of_le paid)
  have originalMember : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box :=
    Eq.mpr (congrArg (fun depth => leaf ∈ PreparedBoxPartitions.cells depth cell.box) sourceDepth) member
  exact Eq.ndrec
    (motive := fun chosen => ∀ finer : EdgeBank (mesh.withDepthFloor chosen),
      (Transport.horizontalSubdivision finer.horizontal extra leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)).forward sheet =
        (bank.horizontal leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet)
    (fun finer => bank.horizontal_refinement extra finer originalMember top sheet) same fine

/-- An old retained vertical leaf side has the same action through its complete finer ordered word.

The original bottom-to-top interval order and the supplied source sheet
are retained. The proof uses the same saved old mesh, actual finer move
bank and original leaf payment, with no additional finite request.
-/
theorem vertical_at_depth (bank : EdgeBank mesh) (originalDepth floor : Nat)
    (sourceDepth : budget.depth = originalDepth) (paid : originalDepth ≤ floor)
    (fine : EdgeBank (mesh.withDepthFloor floor)) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells originalDepth cell.box)
    (right : Bool) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision fine.vertical (floor - originalDepth)
      (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet =
      (bank.vertical (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet := by
  let extra := floor - originalDepth
  have same : budget.depth + extra = floor :=
    (congrArg (fun depth => depth + extra) sourceDepth).trans (Nat.Subtraction.add_sub_of_le paid)
  have originalMember : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box :=
    Eq.mpr (congrArg (fun depth => leaf ∈ PreparedBoxPartitions.cells depth cell.box) sourceDepth) member
  exact Eq.ndrec
    (motive := fun chosen => ∀ finer : EdgeBank (mesh.withDepthFloor chosen),
      (Transport.verticalSubdivision finer.vertical extra (if right then leaf.xUpper else leaf.xLower)
        leaf.yLower leaf.yUpper).forward sheet =
        (bank.vertical (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet)
    (fun finer => bank.vertical_refinement extra finer originalMember right sheet) same fine

end Mesh.EdgeBank

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
