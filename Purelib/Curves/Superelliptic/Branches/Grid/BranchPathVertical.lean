module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
public import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Purelib.Data.List.Pairwise
public import Purelib.Data.Fin.Bijection.Path
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Frame
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Iteration
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement

/-! # Exact original grid cofaces alongside the branch approach's vertical intervals -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open ClearGrid (Interval Cell VerticalLine HorizontalLine)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Grid (FrameBank EdgeBank)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient}

/-- Read the west cells beside the same retained positive vertical edges. -/
private def columnCells (column : Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient))) :
    {first last : Canonical} → Walks.Walk grid first last → List (Cell polynomial ambient)
  | _, _, .nil _ => []
  | _, _, .cons (.vertical band _ _ _) rest => ⟨column, band⟩ :: columnCells column rest
  | _, _, .cons (.horizontal _ _ _ _) rest => columnCells column rest
  | _, _, .cons (.reverse _) rest => columnCells column rest

/-- Endpoint transport changes no original vertical occurrence or incident cell. -/
private theorem columnCells_cast
    (column : Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient)))
    {first last start finish : Canonical} (walk : Walks.Walk grid first last)
    (firstRead : first = start) (lastRead : last = finish) :
    columnCells column (walk.castEndpoints firstRead lastRead) = columnCells column walk := by
  cases firstRead
  cases lastRead
  rfl

/-- Every interval of the same increasing lift supplies its original west cell in the same order. -/
private theorem columnCells_increasing
    (column : Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient)))
    (line : VerticalLine polynomial ambient) (member : line ∈ grid.vertical) :
    {first last : Rational} → (axis : AxisWalks.IncreasingWalk grid.yIntervals first last) →
    columnCells column (Walks.Walk.verticalIncreasing line member axis) =
      axis.edges.map (fun band => (⟨column, band⟩ : Cell polynomial ambient))
  | _, _, .nil _ => rfl
  | _, _, .cons interval _ tail => by
      let cell : Cell polynomial ambient := ⟨column, interval⟩
      change cell :: columnCells column (Walks.Walk.verticalIncreasing line member tail) =
        cell :: tail.edges.map (fun band => (⟨column, band⟩ : Cell polynomial ambient))
      exact congrArg (List.cons cell) (columnCells_increasing column line member tail)

/-- Compose the actual original right-side actions of the retained grid cells in order. -/
@[expose] public def rightColumnMatching {degree : RootDegree} {frames : FrameBank grid degree}
    (edges : EdgeBank frames) (cells : List (Cell polynomial ambient))
    (member : ∀ cell ∈ cells, cell ∈ grid.cells) : Bijection degree.value degree.value :=
  Bijection.along (fun entry : {cell // cell ∈ grid.cells} => edges.sideMatching entry.val entry.property .right)
    (cells.attachWith (fun cell => cell ∈ grid.cells) member)

/-- The same vertical grid edges and the original cell sides read the same retained endpoint frames. -/
private theorem columnMatching_increasing {degree : RootDegree} {frames : FrameBank grid degree}
    (edges : EdgeBank frames)
    (column : Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient)))
    (columnMember : column.upper ∈ grid.vertical) :
    {first last : Rational} → (axis : AxisWalks.IncreasingWalk grid.yIntervals first last) →
    (sheet : Fin degree.value) →
    (member : ∀ cell ∈ columnCells column (Walks.Walk.verticalIncreasing column.upper columnMember axis),
      cell ∈ grid.cells) →
    (rightColumnMatching edges (columnCells column (Walks.Walk.verticalIncreasing column.upper columnMember axis))
      member).forward sheet = (edges.along (Walks.Walk.verticalIncreasing column.upper columnMember axis)).forward sheet
  | _, _, .nil _, _, _ => rfl
  | _, _, .cons band inAxis tail, sheet, member => by
      let cell : Cell polynomial ambient := ⟨column, band⟩
      let route := Walks.Walk.verticalIncreasing column.upper columnMember tail
      let cells := columnCells column route
      have own : cell ∈ grid.cells := member cell List.mem_cons_self
      let remaining := fun row presence => member row (List.mem_cons_of_mem cell presence)
      let edge := Walks.Edge.vertical band inAxis column.upper columnMember
      have localAction : (edges.sideMatching cell own .right).forward sheet =
          (edges.edge edge).matching.forward sheet := by
        change (edges.edge (CellBoundary.Cell.verticalEdge cell own true)).matching.forward sheet = _
        rfl
      change (rightColumnMatching edges cells remaining).forward ((edges.sideMatching cell own .right).forward sheet) =
        (edges.along route).forward ((edges.edge edge).matching.forward sheet)
      exact (columnMatching_increasing edges column columnMember tail _ remaining).trans
        (congrArg (edges.along route).forward localAction)

/-- Retyping the same original vertical line preserves its right-side fold. -/
private theorem columnMatching_line {degree : RootDegree} {frames : FrameBank grid degree}
    (edges : EdgeBank frames)
    (column : Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient)))
    (line : VerticalLine polynomial ambient) (lineMember : line ∈ grid.vertical) (same : column.upper = line)
    {first last : Rational} (axis : AxisWalks.IncreasingWalk grid.yIntervals first last) (sheet : Fin degree.value)
    (member : ∀ cell ∈ columnCells column (Walks.Walk.verticalIncreasing line lineMember axis), cell ∈ grid.cells) :
    (rightColumnMatching edges (columnCells column (Walks.Walk.verticalIncreasing line lineMember axis))
      member).forward sheet = (edges.along (Walks.Walk.verticalIncreasing line lineMember axis)).forward sheet := by
  cases same
  exact columnMatching_increasing edges column lineMember axis sheet member

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- Select the original horizontal interval just west of the branch's retained left side. -/
private def leftInterval (framed : Framed original) (branch : Fin curve.polynomial.natDegree) :
    AxisNeighbors.AtEndpoint framed.bank.grid.xIntervals (framed.bank.cell branch).box.xLower true := by
  let bank := framed.bank
  let member := ((bank.cell branch).anchor_mem (bank.cell_mem branch)).1
  let line := AxisWalks.lookup bank.ambient.xLower bank.grid.vertical framed.frame.xLower
  have left := (framed.hole_interior branch).left
  cases AxisNeighbors.neighbors (bank.cell branch).box.xLower bank.grid.vertical bank.grid.vertical_ordered member with
  | last before _ => exact before
  | interior before _ => exact before
  | first _ minimum => exact (left.2 ((minimum line.entry line.member).trans_eq line.coordinate_eq)).elim
  | singleton only => exact (left.2 ((only line.entry line.member).symm.trans line.coordinate_eq).le).elim

/-- Read the west coface column, its exact fine keys and its original grid sheet action.

The preceding horizontal interval is found once. The cell reader follows
only the supplied vertical walk's retained interval spine. Every displayed
cell belongs to the same grid and its positive right side contributes the
same original native keys in order, including at the two endpoint heights.
-/
private def prepareColumn (framed : Framed original) (branch : Fin curve.polynomial.natDegree)
    (path : framed.BranchFramePath branch) (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat) :
    {cells : List (Cell curve.polynomial framed.bank.ambient) //
      (∀ cell ∈ cells, cell ∈ framed.bank.grid.cells) ∧
      path.2.refinedKeys depth = cells.flatMap (fun cell => GridSide.right.edges depth cell.box) ∧
      ∀ {degree : RootDegree} {frames : FrameBank framed.bank.grid degree} (edges : EdgeBank frames)
        (sheet : Fin degree.value) (member : ∀ cell ∈ cells, cell ∈ framed.bank.grid.cells),
        (rightColumnMatching edges cells member).forward sheet = (edges.along path.2).forward sheet} := by
  let bank := framed.bank
  let frame := framed.frame
  let cell := bank.cell branch
  let member := cell.anchor_mem (bank.cell_mem branch)
  let line := AxisWalks.lookup cell.box.xLower bank.grid.vertical member.1
  let column := leftInterval framed branch
  let cells := columnCells column.interval path.2
  have before : bank.ambient.yLower ≤ cell.box.yLower := (framed.hole_interior branch).bottom.le
  let axis := AxisWalks.increasing bank.ambient.yLower cell.box.yLower bank.grid.horizontal bank.grid.horizontal_ordered
    frame.yLower member.2 before
  let walk := Walks.Walk.verticalIncreasing line.entry line.member axis
  let startRead := congrArg (fun x => point x bank.ambient.yLower) line.coordinate_eq
  let finishRead := congrArg (fun x => point x cell.box.yLower) line.coordinate_eq
  have axisRead : AxisWalks.walk bank.grid.horizontal bank.grid.horizontal_ordered bank.ambient.yLower
      cell.box.yLower frame.yLower member.2 = .forward axis := by
    dsimp only [AxisWalks.walk]
    exact dite_eq_left before
  have native : path.2 = walk.castEndpoints startRead finishRead := by
    rewrite [path_eq, framed.prepareBranchFramePath_vertical branch]
    change (Walks.Walk.verticalAxis line.entry line.member (AxisWalks.walk bank.grid.horizontal
      bank.grid.horizontal_ordered bank.ambient.yLower cell.box.yLower frame.yLower member.2)).castEndpoints
      startRead finishRead = _
    rewrite [axisRead]
    rfl
  have cellRead : cells = axis.edges.map (fun band => (⟨column.interval, band⟩ : Cell curve.polynomial bank.ambient)) :=
    (congrArg (columnCells column.interval) native).trans
      ((columnCells_cast column.interval walk startRead finishRead).trans
        (columnCells_increasing column.interval line.entry line.member axis))
  refine ⟨cells, ?_, ?_, ?_⟩
  · intro current belongs
    obtain ⟨band, retained, equal⟩ := Map.mem_map.mp (cellRead ▸ belongs)
    exact equal ▸ Cell.mem_of_intervals _ _ column.member (axis.edge_mem band retained)
  · let originalBand (band : Interval (HorizontalLine.coordinate (polynomial := curve.polynomial)
        (ambient := bank.ambient))) := PreparedBoxBoundary.verticalEdges depth line.entry.coordinate
      band.lower.coordinate band.upper.coordinate
    let sideBand (band : Interval (HorizontalLine.coordinate (polynomial := curve.polynomial)
        (ambient := bank.ambient))) := GridSide.right.edges depth (⟨column.interval, band⟩ : Cell curve.polynomial
          bank.ambient).box
    have height : line.entry.coordinate = column.interval.upper.coordinate :=
      line.coordinate_eq.trans column.endpoint_eq.symm
    have equality : ∀ band, originalBand band = sideBand band := fun band =>
      congrArg (fun x => PreparedBoxBoundary.verticalEdges depth x band.lower.coordinate band.upper.coordinate) height
    have raw := (congrArg (Walks.Walk.refinedKeys depth) native).trans
      ((Walks.Walk.refinedKeys_castEndpoints depth walk startRead finishRead).trans
        (Walks.Walk.refinedKeys_verticalIncreasing depth line.entry line.member axis))
    have words := Flatten.flatMap_congr_direct originalBand sideBand axis.edges (fun band _ => equality band)
    let sideKeys (current : Cell curve.polynomial bank.ambient) := GridSide.right.edges depth current.box
    let readBand (band : Interval (HorizontalLine.coordinate (polynomial := curve.polynomial)
        (ambient := bank.ambient))) : Cell curve.polynomial bank.ambient := ⟨column.interval, band⟩
    exact raw.trans (words.trans ((Flatten.flatMap_map sideKeys readBand axis.edges).symm.trans
      (congrArg (List.flatMap sideKeys) cellRead.symm)))
  · intro degree frames edges sheet member
    have sameCells : cells = columnCells column.interval walk :=
      (congrArg (columnCells column.interval) native).trans
        (columnCells_cast column.interval walk startRead finishRead)
    have sameLine : column.interval.upper = line.entry :=
      Pairwise.ordered_eq bank.grid.vertical_ordered
        (Interval.endpoints_mem bank.grid.vertical bank.grid.vertical_ordered column.member).2 line.member
        (column.endpoint_eq.trans line.coordinate_eq.symm)
    have localMember : ∀ current ∈ columnCells column.interval walk, current ∈ bank.grid.cells :=
      sameCells ▸ member
    have exactFold := columnMatching_line edges column.interval line.entry line.member sameLine axis sheet localMember
    have sameInput : (⟨cells, member⟩ : {rows : List (Cell curve.polynomial bank.ambient) //
        ∀ current ∈ rows, current ∈ bank.grid.cells}) = ⟨columnCells column.interval walk, localMember⟩ :=
      Subtype.ext sameCells
    have atCells := congrArg (fun input => (rightColumnMatching edges input.val input.property).forward sheet)
      sameInput
    exact atCells.trans (exactFold.trans ((edges.along_castEndpoints walk startRead finishRead sheet).symm.trans
      (congrArg (fun route => (edges.along route).forward sheet) native.symm)))

/-- Read all actual west coface cells of the original ascending branch approach.

The cell reader follows the supplied walk. Each returned cell belongs to
the same grid, and its positive right side contributes the original native
keys in order.
-/
public def prepareVerticalSideColumn (framed : Framed original) (branch : Fin curve.polynomial.natDegree)
    (path : framed.BranchFramePath branch) (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat) :
    {cells : List (Cell curve.polynomial framed.bank.ambient) //
      (∀ cell ∈ cells, cell ∈ framed.bank.grid.cells) ∧
      path.2.refinedKeys depth = cells.flatMap (fun cell => GridSide.right.edges depth cell.box)} :=
  let saved := prepareColumn framed branch path path_eq depth
  ⟨saved.val, saved.property.1, saved.property.2.1⟩

/-- The actual west side column transports the same input sheet as the original ascending walk. -/
public theorem prepareVerticalSideColumn_along (framed : Framed original) (branch : Fin curve.polynomial.natDegree)
    (path : framed.BranchFramePath branch) (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat)
    {degree : RootDegree} {frames : FrameBank framed.bank.grid degree} (edges : EdgeBank frames)
    (sheet : Fin degree.value) :
    let saved := framed.prepareVerticalSideColumn branch path path_eq depth
    (rightColumnMatching edges saved.val saved.property.1).forward sheet = (edges.along path.2).forward sheet :=
  (prepareColumn framed branch path path_eq depth).property.2.2 edges sheet _

/-- The sheet paid by the original bottom approach enters the vertical column at the same grid frame.

Composing the right-side column at that input reaches the actual saved
branch-anchor sheet of the complete two-piece branch path.
-/
public theorem prepareVerticalSideColumn_fromBottomRight (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) (path : framed.BranchFramePath branch)
    (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat)
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩} (edges : EdgeBank frames)
    (bottomRight : Fin sheets) :
    let saved := framed.prepareVerticalSideColumn branch path path_eq depth
    let atColumn := (edges.along path.1).forward bottomRight
    (rightColumnMatching edges saved.val saved.property.1).forward atColumn =
      (path.matching edges).forward bottomRight :=
  let atColumn := (edges.along path.1).forward bottomRight
  (framed.prepareVerticalSideColumn_along branch path path_eq depth edges atColumn).trans
    ((edges.along_append path.1 path.2 bottomRight).symm.trans
      (congrArg (fun matching : Bijection sheets sheets => matching.forward bottomRight)
        (BranchFramePath.matching_eq edges path).symm))

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
