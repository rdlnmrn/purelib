module

public import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Iteration
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Topology.Chain.PathBoundary.BijectionWords
import Purelib.Data.List.Attach.Words
import Purelib.Data.List.Reverse

/-! The original cached grid-edge actions compose around the same retained
ambient side table. Opposite sides use the same axis payloads in reverse
order and the original inverse matchings. -/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}

/-- Transporting only original grid-walk endpoints preserves its same cached action. -/
theorem along_castEndpoints (bank : EdgeBank frames) {first last before after : Gaussian.Basic.Canonical}
    (walk : Walks.Walk grid first last) (firstEqual : first = before) (lastEqual : last = after)
    (sheet : Fin degree.value) :
    (bank.along (walk.castEndpoints firstEqual lastEqual)).forward sheet = (bank.along walk).forward sheet := by
  cases firstEqual
  cases lastEqual
  rfl

/-- A reversed original walk accumulator applies the same retained inverse before its unchanged suffix. -/
private theorem along_reverseOnto (bank : EdgeBank frames) :
    {first middle last : Gaussian.Basic.Canonical} →
    (before : Walks.Walk grid first middle) → (after : Walks.Walk grid first last) →
    (sheet : Fin degree.value) →
    (bank.along (before.reverseOnto after)).forward sheet =
      (bank.along after).forward ((bank.along before).backward sheet)
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .cons edge tail, after, sheet => by
      have original := along_reverseOnto bank tail (.cons (.reverse edge) after) sheet
      exact original.trans (congrArg (bank.along after).forward
        (bank.edge_reverse_forward edge ((bank.along tail).backward sheet)))

/-- Reversing the same actual grid walk applies its original complete inverse sheet action. -/
theorem along_reverse (bank : EdgeBank frames) {first last : Gaussian.Basic.Canonical}
    (walk : Walks.Walk grid first last) (sheet : Fin degree.value) :
    (bank.along walk.reverse).forward sheet = (bank.along walk).backward sheet :=
  along_reverseOnto bank walk (.nil first) sheet

/-- Read the original cached cell-side action in its positive boundary orientation.

The original horizontal and vertical connections remain unchanged. The
top and left selectors read their inverses, retaining the same original
entry, continuation and endpoint classifications.
-/
@[expose] def sideMatching (bank : EdgeBank frames) (cell : ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) : GridSide → Fin.Bijection degree.value degree.value
  | .bottom => (bank.horizontal cell member false).matching
  | .right => (bank.vertical cell member true).matching
  | .top => (bank.horizontal cell member true).matching.reverse
  | .left => (bank.vertical cell member false).matching.reverse

/-- Equal original cells read the same cached side matching with either membership proof. -/
theorem sideMatching_congr (bank : EdgeBank frames) {first last : ClearGrid.Cell polynomial ambient}
    (same : first = last) (firstMember : first ∈ grid.cells) (lastMember : last ∈ grid.cells) (side : GridSide) :
    bank.sideMatching first firstMember side = bank.sideMatching last lastMember side := by
  cases same
  rfl

/-- Read the positive matching at one retained horizontal-axis interval. -/
private def horizontalMatching (bank : EdgeBank frames)
    (vertical : ClearGrid.Interval (ClearGrid.HorizontalLine.coordinate
      (polynomial := polynomial) (ambient := ambient)))
    (verticalMember : vertical ∈ grid.yIntervals) (top : Bool)
    (interval : {value // value ∈ grid.xIntervals}) : Fin.Bijection degree.value degree.value :=
  (bank.horizontal ⟨interval.val, vertical⟩
    (ClearGrid.Cell.mem_of_intervals _ _ interval.property verticalMember) top).matching

/-- Read the positive matching at one retained vertical-axis interval. -/
private def verticalMatching (bank : EdgeBank frames)
    (horizontal : ClearGrid.Interval (ClearGrid.VerticalLine.coordinate
      (polynomial := polynomial) (ambient := ambient)))
    (horizontalMember : horizontal ∈ grid.xIntervals) (right : Bool)
    (interval : {value // value ∈ grid.yIntervals}) : Fin.Bijection degree.value degree.value :=
  (bank.vertical ⟨horizontal, interval.val⟩
    (ClearGrid.Cell.mem_of_intervals _ _ horizontalMember interval.property) right).matching

/-- The same increasing horizontal walk reads its original interval actions in their retained order. -/
private theorem horizontal_increasing (bank : EdgeBank frames)
    (line : ClearGrid.HorizontalLine polynomial ambient) (member : line ∈ grid.horizontal) :
    {first last : Rational} → (walk : AxisWalks.IncreasingWalk grid.xIntervals first last) →
    (sheet : Fin degree.value) →
    (bank.along (Walks.Walk.horizontalIncreasing line member walk)).forward sheet =
      (Fin.Bijection.along
        (fun interval : {value // value ∈ grid.xIntervals} =>
          (bank.edge (.horizontal interval.val interval.property line member)).matching)
        (walk.edges.attachWith (fun interval => interval ∈ grid.xIntervals)
          (fun interval included => walk.edge_mem interval included))).forward sheet
  | _, _, .nil _, _ => rfl
  | _, _, .cons interval included tail, sheet =>
      horizontal_increasing bank line member tail
        ((bank.edge (.horizontal interval included line member)).matching.forward sheet)

/-- The same increasing vertical walk reads its original interval actions in their retained order. -/
private theorem vertical_increasing (bank : EdgeBank frames)
    (line : ClearGrid.VerticalLine polynomial ambient) (member : line ∈ grid.vertical) :
    {first last : Rational} → (walk : AxisWalks.IncreasingWalk grid.yIntervals first last) →
    (sheet : Fin degree.value) →
    (bank.along (Walks.Walk.verticalIncreasing line member walk)).forward sheet =
      (Fin.Bijection.along
        (fun interval : {value // value ∈ grid.yIntervals} =>
          (bank.edge (.vertical interval.val interval.property line member)).matching)
        (walk.edges.attachWith (fun interval => interval ∈ grid.yIntervals)
          (fun interval included => walk.edge_mem interval included))).forward sheet
  | _, _, .nil _, _ => rfl
  | _, _, .cons interval included tail, sheet =>
      vertical_increasing bank line member tail ((bank.edge (.vertical interval included line member)).matching.forward
        sheet)

/-- The original horizontal cell connection and axis edge select the identical retained positive entry. -/
private theorem horizontal_lookup (bank : EdgeBank frames)
    (vertical : ClearGrid.Interval (ClearGrid.HorizontalLine.coordinate
      (polynomial := polynomial) (ambient := ambient)))
    (verticalMember : vertical ∈ grid.yIntervals) (top : Bool)
    (line : ClearGrid.HorizontalLine polynomial ambient) (lineMember : line ∈ grid.horizontal)
    (height : (if top then vertical.upper.coordinate else vertical.lower.coordinate) = line.coordinate)
    (interval : {value // value ∈ grid.xIntervals}) (sheet : Fin degree.value) :
    (horizontalMatching bank vertical verticalMember top interval).forward sheet =
      (bank.edge (.horizontal interval.val interval.property line lineMember)).matching.forward sheet := by
  have key := congrArg (fun y =>
    (point interval.val.lower.coordinate y, point interval.val.upper.coordinate y)) height
  cases top <;> exact congrArg (fun entry : Entry frames => entry.matching.forward sheet)
    (Entry.lookup_congr key bank.entries _ _)

/-- The original vertical cell connection and axis edge select the identical retained positive entry. -/
private theorem vertical_lookup (bank : EdgeBank frames)
    (horizontal : ClearGrid.Interval (ClearGrid.VerticalLine.coordinate
      (polynomial := polynomial) (ambient := ambient)))
    (horizontalMember : horizontal ∈ grid.xIntervals) (right : Bool)
    (line : ClearGrid.VerticalLine polynomial ambient) (lineMember : line ∈ grid.vertical)
    (width : (if right then horizontal.upper.coordinate else horizontal.lower.coordinate) = line.coordinate)
    (interval : {value // value ∈ grid.yIntervals}) (sheet : Fin degree.value) :
    (verticalMatching bank horizontal horizontalMember right interval).forward sheet =
      (bank.edge (.vertical interval.val interval.property line lineMember)).matching.forward sheet := by
  have key := congrArg (fun x =>
    (point x interval.val.lower.coordinate, point x interval.val.upper.coordinate)) width
  cases right <;> exact congrArg (fun entry : Entry frames => entry.matching.forward sheet)
    (Entry.lookup_congr key bank.entries _ _)

/-- The same full horizontal axis reads the original cell-side cache at its retained height. -/
private theorem horizontal_axis (bank : EdgeBank frames) (axes : AmbientFrame.Axes grid)
    (vertical : ClearGrid.Interval (ClearGrid.HorizontalLine.coordinate
      (polynomial := polynomial) (ambient := ambient)))
    (verticalMember : vertical ∈ grid.yIntervals) (top : Bool)
    (height : Rational) (heightMember : height ∈ grid.horizontal.map ClearGrid.HorizontalLine.coordinate)
    (height_eq : (if top then vertical.upper.coordinate else vertical.lower.coordinate) = height)
    (sheet : Fin degree.value) :
    (Fin.Bijection.along (horizontalMatching bank vertical verticalMember top) grid.xIntervals.attach).forward sheet =
      (bank.along (axes.horizontal height heightMember)).forward sheet := by
  let line := AxisWalks.lookup height grid.horizontal heightMember
  let step := fun interval : {value // value ∈ grid.xIntervals} =>
    (bank.edge (.horizontal interval.val interval.property line.entry line.member)).matching
  have compared := Fin.Bijection.along_congr (horizontalMatching bank vertical verticalMember top) step
    grid.xIntervals.attach (fun interval _included label =>
      horizontal_lookup bank vertical verticalMember top line.entry line.member
        (height_eq.trans line.coordinate_eq.symm) interval label) sheet
  have ordered := attachWith_congr axes.x_edges
    (fun interval included => axes.x.edge_mem interval included) (fun _ included => included)
  have trace := horizontal_increasing bank line.entry line.member axes.x sheet
  have retained := trace.trans (congrArg (fun values => (Fin.Bijection.along step values).forward sheet) ordered)
  have endpoints := bank.along_castEndpoints
    (Walks.Walk.horizontalIncreasing line.entry line.member axes.x)
    (congrArg (point ambient.xLower) line.coordinate_eq)
    (congrArg (point ambient.xUpper) line.coordinate_eq) sheet
  exact compared.trans (endpoints.trans retained).symm

/-- The same full vertical axis reads the original cell-side cache at its retained coordinate. -/
private theorem vertical_axis (bank : EdgeBank frames) (axes : AmbientFrame.Axes grid)
    (horizontal : ClearGrid.Interval (ClearGrid.VerticalLine.coordinate
      (polynomial := polynomial) (ambient := ambient)))
    (horizontalMember : horizontal ∈ grid.xIntervals) (right : Bool)
    (width : Rational) (widthMember : width ∈ grid.vertical.map ClearGrid.VerticalLine.coordinate)
    (width_eq : (if right then horizontal.upper.coordinate else horizontal.lower.coordinate) = width)
    (sheet : Fin degree.value) :
    (Fin.Bijection.along (verticalMatching bank horizontal horizontalMember right)
      grid.yIntervals.attach).forward sheet =
      (bank.along (axes.vertical width widthMember)).forward sheet := by
  let line := AxisWalks.lookup width grid.vertical widthMember
  let step := fun interval : {value // value ∈ grid.yIntervals} =>
    (bank.edge (.vertical interval.val interval.property line.entry line.member)).matching
  have compared := Fin.Bijection.along_congr (verticalMatching bank horizontal horizontalMember right) step
    grid.yIntervals.attach (fun interval _included label =>
      vertical_lookup bank horizontal horizontalMember right line.entry line.member
        (width_eq.trans line.coordinate_eq.symm) interval label) sheet
  have ordered := attachWith_congr axes.y_edges
    (fun interval included => axes.y.edge_mem interval included) (fun _ included => included)
  have trace := vertical_increasing bank line.entry line.member axes.y sheet
  have retained := trace.trans (congrArg (fun values => (Fin.Bijection.along step values).forward sheet) ordered)
  have endpoints := bank.along_castEndpoints
    (Walks.Walk.verticalIncreasing line.entry line.member axes.y)
    (congrArg (fun x => point x ambient.yLower) line.coordinate_eq)
    (congrArg (fun x => point x ambient.yUpper) line.coordinate_eq) sheet
  exact compared.trans (endpoints.trans retained).symm

/-- The complete original ambient side table has the same cached sheet action as its actual perimeter walk.

The original endpoint intervals determine all four side blocks. Positive
blocks use the same exact Entry.lookup keys as the retained axis walks.
Negative blocks reverse those blocks and the same original matchings.
No single-cycle, winding or additional owner comparison is supplied.
-/
theorem frame_along (bank : EdgeBank frames) (frame : AmbientFrame grid)
    (left : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false)
    (right : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (top : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun entry : {value : ClearGrid.Cell polynomial ambient × GridSide // value.1 ∈ grid.cells} =>
        bank.sideMatching entry.val.1 entry.property entry.val.2)
      ((AmbientFrame.boundaryCells left right bottom top).attachWith (fun entry => entry.1 ∈ grid.cells)
        (fun entry member => ((AmbientFrame.mem_boundaryCells left right bottom top entry).mp member).1))).forward
          sheet =
      (bank.along frame.boundary).forward sheet := by
  let step := fun entry : {value : ClearGrid.Cell polynomial ambient × GridSide // value.1 ∈ grid.cells} =>
    bank.sideMatching entry.val.1 entry.property entry.val.2
  let horizontalRows := fun (vertical : ClearGrid.Interval
      (ClearGrid.HorizontalLine.coordinate (polynomial := polynomial) (ambient := ambient))) (side : GridSide)
      (interval : ClearGrid.Interval
        (ClearGrid.VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient))) =>
    ((⟨interval, vertical⟩ : ClearGrid.Cell polynomial ambient), side)
  let verticalRows := fun (horizontal : ClearGrid.Interval
      (ClearGrid.VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient))) (side : GridSide)
      (interval : ClearGrid.Interval
        (ClearGrid.HorizontalLine.coordinate (polynomial := polynomial) (ambient := ambient))) =>
    ((⟨horizontal, interval⟩ : ClearGrid.Cell polynomial ambient), side)
  have horizontalRead (vertical) (verticalMember : vertical ∈ grid.yIntervals) (side : GridSide)
      (intervals : List _) (included : ∀ interval ∈ intervals, interval ∈ grid.xIntervals)
      (valid : ∀ entry ∈ intervals.map (horizontalRows vertical side), entry.1 ∈ grid.cells)
      (label : Fin degree.value) :
      (Fin.Bijection.along step
        ((intervals.map (horizontalRows vertical side)).attachWith (fun entry => entry.1 ∈ grid.cells) valid)).forward
          label =
        (Fin.Bijection.along
          (fun interval : {value // value ∈ grid.xIntervals} =>
            bank.sideMatching ⟨interval.val, vertical⟩
              (ClearGrid.Cell.mem_of_intervals _ _ interval.property verticalMember) side)
          (intervals.attachWith (fun interval => interval ∈ grid.xIntervals) included)).forward label := by
    have mapped := attachWith_map intervals (horizontalRows vertical side) included valid
      (fun interval member => ClearGrid.Cell.mem_of_intervals _ _ member verticalMember)
    exact (congrArg (fun values => (Fin.Bijection.along step values).forward label) mapped.symm).trans
      (Fin.Bijection.along_map step _ _ label)
  have verticalRead (horizontal) (horizontalMember : horizontal ∈ grid.xIntervals) (side : GridSide)
      (intervals : List _) (included : ∀ interval ∈ intervals, interval ∈ grid.yIntervals)
      (valid : ∀ entry ∈ intervals.map (verticalRows horizontal side), entry.1 ∈ grid.cells)
      (label : Fin degree.value) :
      (Fin.Bijection.along step
        ((intervals.map (verticalRows horizontal side)).attachWith (fun entry => entry.1 ∈ grid.cells) valid)).forward
          label =
        (Fin.Bijection.along
          (fun interval : {value // value ∈ grid.yIntervals} =>
            bank.sideMatching ⟨horizontal, interval.val⟩
              (ClearGrid.Cell.mem_of_intervals _ _ horizontalMember interval.property) side)
          (intervals.attachWith (fun interval => interval ∈ grid.yIntervals) included)).forward label := by
    have mapped := attachWith_map intervals (verticalRows horizontal side) included valid
      (fun interval member => ClearGrid.Cell.mem_of_intervals _ _ horizontalMember member)
    exact (congrArg (fun values => (Fin.Bijection.along step values).forward label) mapped.symm).trans
      (Fin.Bijection.along_map step _ _ label)
  have lower (valid) (label : Fin degree.value) :=
    (horizontalRead bottom.interval bottom.member .bottom grid.xIntervals (fun _ member => member) valid label).trans
      (horizontal_axis bank frame.axes bottom.interval bottom.member false ambient.yLower frame.yLower
        bottom.endpoint_eq label)
  have east (valid) (label : Fin degree.value) :=
    (verticalRead right.interval right.member .right grid.yIntervals (fun _ member => member) valid label).trans
      (vertical_axis bank frame.axes right.interval right.member true ambient.xUpper frame.xUpper
        right.endpoint_eq label)
  have upper (valid) (label : Fin degree.value) := by
    have read := horizontalRead top.interval top.member .top grid.xIntervals.reverse
      (fun interval member => (Reverse.mem_reverse _).mp member) valid label
    have reversed := attachWith_reverse grid.xIntervals (fun _ member => member)
      (fun interval member => (Reverse.mem_reverse _).mp member)
    have order := congrArg (fun values => (Fin.Bijection.along
      (fun interval => (horizontalMatching bank top.interval top.member true interval).reverse) values).forward label)
        reversed
    exact read.trans (order.trans ((Fin.Bijection.along_reverse
      (horizontalMatching bank top.interval top.member true) grid.xIntervals.attach label).trans
        ((Fin.Bijection.Basic.reverse_same
          (fun index => horizontal_axis bank frame.axes top.interval top.member true ambient.yUpper frame.yUpper
            top.endpoint_eq index) label).trans
              (bank.along_reverse (frame.axes.horizontal ambient.yUpper frame.yUpper) label).symm)))
  have west (valid) (label : Fin degree.value) := by
    have read := verticalRead left.interval left.member .left grid.yIntervals.reverse
      (fun interval member => (Reverse.mem_reverse _).mp member) valid label
    have reversed := attachWith_reverse grid.yIntervals (fun _ member => member)
      (fun interval member => (Reverse.mem_reverse _).mp member)
    have order := congrArg (fun values => (Fin.Bijection.along
      (fun interval => (verticalMatching bank left.interval left.member false interval).reverse) values).forward label)
        reversed
    exact read.trans (order.trans ((Fin.Bijection.along_reverse
      (verticalMatching bank left.interval left.member false) grid.yIntervals.attach label).trans
        ((Fin.Bijection.Basic.reverse_same
          (fun index => vertical_axis bank frame.axes left.interval left.member false ambient.xLower frame.xLower
            left.endpoint_eq index) label).trans
              (bank.along_reverse (frame.axes.vertical ambient.xLower frame.xLower) label).symm)))
  unfold AmbientFrame.boundaryCells AmbientFrame.boundary
  rewrite [attachWith_append, attachWith_append, attachWith_append,
    Fin.Bijection.along_append, Fin.Bijection.along_append, Fin.Bijection.along_append,
    bank.along_append, bank.along_append, bank.along_append]
  rewrite [lower, east, upper, west]
  rfl

end Purelib.RootIsolation.Power.Grid.EdgeBank

end
