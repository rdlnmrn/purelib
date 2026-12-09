module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
public import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
import Purelib.Polynomial.Geometry.Grid.WindowAxes
import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Purelib.Data.List.Attach.Words
import Purelib.Data.List.Pairwise
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Frame
public import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement

/-! # The original branch approach as a signed suffix of the saved bottom frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open ClearGrid (Interval Cell HorizontalLine VerticalLine)
open Purelib.RootIsolation.Power.Grid (EdgeBank FrameBank)
open AxisWalks (IncreasingWalk)
open WindowAxes.IncreasingWalk (edges_eq_filter)

/-- Between the same outer endpoints, consecutive retained axis pieces partition the original interval spine. -/
private theorem split_axis_edges {Alpha : Type} {key : Alpha → Rational} {intervals : List (Interval key)}
    {entries : List Alpha} (ordered : entries.Pairwise (fun first last => key first < key last))
    (intervalsRead : intervals = Interval.adjacent entries ordered) :
    {first middle last : Rational} → (left : IncreasingWalk intervals first middle) →
    (right : IncreasingWalk intervals middle last) → {start : Rational} →
    (whole : IncreasingWalk intervals start last) → start = first → whole.edges = left.edges ++ right.edges
  | _, _, _, .nil _, right, _, whole, start => by
      cases start
      have separated := intervalsRead.symm ▸ Interval.adjacent_pairwise entries ordered
      exact (edges_eq_filter separated whole).trans (edges_eq_filter separated right).symm
  | _, _, _, .cons interval member tail, right, _, .nil _, start =>
      ((interval.ordered.trans_le (tail.ordered.trans right.ordered)).2
        (start ▸ le_rfl)).elim
  | _, _, _, .cons interval member tail, right, _, .cons first used rest, start => by
      have usedOn := intervalsRead ▸ used
      have memberOn := intervalsRead ▸ member
      have same := AxisNeighbors.eq_of_lower ordered usedOn memberOn start
      cases same
      exact congrArg (List.cons interval) (split_axis_edges ordered intervalsRead tail right rest rfl)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- Read the original bottom frame as a prefix followed by the exact reversed branch approach.

The true branch cell's left coordinate splits the retained increasing
axis. Its searched branch approach runs right-to-left on that same line.
Reversing the native keys gives the positive suffix in the original frame.
-/
public theorem prepareBranchFramePath_bottom_suffix (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) (depth : Nat) :
    ∃ prefixKeys : List PreparedBoxBoundary.Edge,
      (framed.frame.axes.horizontal framed.bank.ambient.yLower framed.frame.yLower).refinedKeys depth =
        prefixKeys ++
          PreparedBoxBoundary.reverseEdges ((framed.prepareBranchFramePath branch).1.refinedKeys depth) := by
  let bank := framed.bank
  let frame := framed.frame
  let target := (bank.cell branch).box.xLower
  let member := ((bank.cell branch).anchor_mem (bank.cell_mem branch)).1
  let selected := AxisWalks.lookup bank.ambient.yLower bank.grid.horizontal frame.yLower
  have inside := framed.hole_interior branch
  have before : bank.ambient.xLower ≤ target := inside.left.le
  have after : target < bank.ambient.xUpper := (bank.cell branch).box.x_valid.trans_lt inside.right
  let left := AxisWalks.increasing bank.ambient.xLower target bank.grid.vertical bank.grid.vertical_ordered
    frame.xLower member before
  let right := AxisWalks.increasing target bank.ambient.xUpper bank.grid.vertical bank.grid.vertical_ordered
    member frame.xUpper (le_of_not_ge (not_le_of_gt after))
  let segments (interval : Interval (Alpha := ClearGrid.VerticalLine curve.polynomial bank.ambient)
      ClearGrid.VerticalLine.coordinate) := PreparedBoxBoundary.horizontalEdges depth
    interval.lower.coordinate interval.upper.coordinate selected.entry.coordinate
  let whole := frame.axes.x
  have wholeRead : (frame.axes.horizontal bank.ambient.yLower frame.yLower).refinedKeys depth =
      whole.edges.flatMap segments :=
    (Walks.Walk.refinedKeys_castEndpoints depth (Walks.Walk.horizontalIncreasing selected.entry selected.member whole)
      (congrArg (point bank.ambient.xLower) selected.coordinate_eq)
      (congrArg (point bank.ambient.xUpper) selected.coordinate_eq)).trans
        (Walks.Walk.refinedKeys_horizontalIncreasing depth selected.entry selected.member whole)
  have axisRead : AxisWalks.walk bank.grid.vertical bank.grid.vertical_ordered bank.ambient.xUpper target
      frame.xUpper member = .backward right := by
    dsimp only [AxisWalks.walk]
    exact dite_eq_right (not_le_of_gt after)
  have legRead : (framed.prepareBranchFramePath branch).1.refinedKeys depth =
      PreparedBoxBoundary.reverseEdges (right.edges.flatMap segments) := by
    rewrite [framed.prepareBranchFramePath_bottom branch]
    change ((Walks.Walk.horizontalAxis selected.entry selected.member
      (AxisWalks.walk bank.grid.vertical bank.grid.vertical_ordered bank.ambient.xUpper target
        frame.xUpper member)).castEndpoints (congrArg (point bank.ambient.xUpper) selected.coordinate_eq)
          (congrArg (point target) selected.coordinate_eq)).refinedKeys depth = _
    rewrite [Walks.Walk.refinedKeys_castEndpoints, axisRead]
    exact (Walks.Walk.refinedKeys_reverse depth _).trans
      (congrArg PreparedBoxBoundary.reverseEdges
        (Walks.Walk.refinedKeys_horizontalIncreasing depth selected.entry selected.member right))
  have intervals := split_axis_edges bank.grid.vertical_ordered rfl left right whole rfl
  refine ⟨left.edges.flatMap segments, wholeRead.trans ?_⟩
  exact (congrArg (List.flatMap segments) intervals).trans ((Flatten.flatMap_append segments _ _).trans
    (congrArg (List.append (left.edges.flatMap segments))
      ((PreparedBoxBoundary.reverseEdges_reverseEdges (right.edges.flatMap segments)).symm.trans
        (congrArg PreparedBoxBoundary.reverseEdges legRead.symm))))

/-- The bottom frame keeps one full dyadic row per original horizontal grid interval. -/
public theorem frame_bottom_length (framed : Framed original) (depth : Nat) :
    ((framed.frame.axes.horizontal framed.bank.ambient.yLower framed.frame.yLower).refinedKeys depth).length =
      (2 ^ depth) * framed.bank.grid.xIntervals.length := by
  let bank := framed.bank
  let frame := framed.frame
  let selected := AxisWalks.lookup bank.ambient.yLower bank.grid.horizontal frame.yLower
  let whole := frame.axes.x
  let segments (interval : Interval (Alpha := ClearGrid.VerticalLine curve.polynomial bank.ambient)
      ClearGrid.VerticalLine.coordinate) := PreparedBoxBoundary.horizontalEdges depth
    interval.lower.coordinate interval.upper.coordinate selected.entry.coordinate
  have keys : (frame.axes.horizontal bank.ambient.yLower frame.yLower).refinedKeys depth =
      whole.edges.flatMap segments :=
    (Walks.Walk.refinedKeys_castEndpoints depth (Walks.Walk.horizontalIncreasing selected.entry selected.member whole)
      (congrArg (point bank.ambient.xLower) selected.coordinate_eq)
      (congrArg (point bank.ambient.xUpper) selected.coordinate_eq)).trans
        (Walks.Walk.refinedKeys_horizontalIncreasing depth selected.entry selected.member whole)
  exact (congrArg List.length keys).trans ((Flatten.flatMap_length_of_constant whole.edges segments (2 ^ depth)
    (fun interval _ => PreparedBoxBoundary.horizontalEdges_length depth interval.lower.coordinate
      interval.upper.coordinate selected.entry.coordinate)).trans
    ((congrArg (fun edges => edges.length * (2 ^ depth)) frame.axes.x_edges).trans (Nat.mul_comm _ _)))

/-- The positive branch-approach reversal occupies the exact final positions of the original bottom frame word.

The native offset uses the original row width and the actual branch word's
extent. The saved frame prefix and following frame sides retain their
original order, with the positive branch word between them.
-/
public theorem prepareBranchFramePath_bottom_positions (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) (depth : Nat) :
    let leg := (framed.prepareBranchFramePath branch).1.reverse.refinedKeys depth
    let perimeter := framed.exterior.refinedKeys depth
    let start := (2 ^ depth) * framed.bank.grid.xIntervals.length - leg.length
    ∃ rest, perimeter = perimeter.take start ++ (leg ++ rest) := by
  let bank := framed.bank
  let frame := framed.frame
  let axes := frame.axes
  let bottom := axes.horizontal bank.ambient.yLower frame.yLower
  let other := (axes.vertical bank.ambient.xUpper frame.xUpper).append
    ((axes.horizontal bank.ambient.yUpper frame.yUpper).reverse.append
      (axes.vertical bank.ambient.xLower frame.xLower).reverse)
  let leg := (framed.prepareBranchFramePath branch).1.reverse.refinedKeys depth
  let perimeter := framed.exterior.refinedKeys depth
  let total := (2 ^ depth) * bank.grid.xIntervals.length
  let start := total - leg.length
  have whole : perimeter = bottom.refinedKeys depth ++ other.refinedKeys depth :=
    bottom.refinedKeys_append depth other
  obtain ⟨prefixKeys, split⟩ := framed.prepareBranchFramePath_bottom_suffix branch depth
  have positive : bottom.refinedKeys depth = prefixKeys ++ leg := split.trans
    (congrArg (List.append prefixKeys) ((framed.prepareBranchFramePath branch).1.refinedKeys_reverse depth).symm)
  have lengths : prefixKeys.length + leg.length = total :=
    (Append.length_append prefixKeys leg).symm.trans ((congrArg List.length positive).symm.trans
      (framed.frame_bottom_length depth))
  have offset : start = prefixKeys.length := (congrArg (fun count => count - leg.length) lengths).symm.trans
    (Nat.add_sub_cancel prefixKeys.length leg.length)
  have pieces : perimeter = prefixKeys ++ (leg ++ other.refinedKeys depth) := whole.trans
    ((congrArg (fun keys => keys ++ other.refinedKeys depth) positive).trans (Append.append_assoc _ _ _))
  have head : perimeter.take start = prefixKeys :=
    (congrArg₂ (fun entries count => entries.take count) pieces offset).trans (Append.take_length_append _ _)
  exact ⟨other.refinedKeys depth, pieces.trans (congrArg (fun keys => keys ++ (leg ++ other.refinedKeys depth))
    head.symm)⟩

section Matching

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : RootDegree} {frames : FrameBank grid degree}

/-- Compose the original bottom-cell matchings on a retained ordered horizontal interval list. -/
@[expose] public def bottomMatching (edges : EdgeBank frames)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (intervals : List (Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient))))
    (included : ∀ interval ∈ intervals, interval ∈ grid.xIntervals) : Bijection degree.value degree.value :=
  Bijection.along (fun interval : {value // value ∈ grid.xIntervals} =>
    edges.sideMatching ⟨interval.val, bottom.interval⟩
      (Cell.mem_of_intervals _ _ interval.property bottom.member) .bottom)
    (intervals.attachWith (fun interval => interval ∈ grid.xIntervals) included)

/-- Equal original interval lists give the same bottom action with their respective membership proofs. -/
private theorem bottomMatching_congr (edges : EdgeBank frames)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    {front back : List (Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient)))}
    (same : front = back) (first : ∀ interval ∈ front, interval ∈ grid.xIntervals)
    (last : ∀ interval ∈ back, interval ∈ grid.xIntervals) (sheet : Fin degree.value) :
    (bottomMatching edges bottom front first).forward sheet =
      (bottomMatching edges bottom back last).forward sheet := by
  cases same
  rfl

/-- Cutting the same ordered bottom-cell fold composes its retained two actions. -/
private theorem bottomMatching_append (edges : EdgeBank frames)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (front back : List (Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient))))
    (all : ∀ interval ∈ front ++ back, interval ∈ grid.xIntervals)
    (first : ∀ interval ∈ front, interval ∈ grid.xIntervals)
    (last : ∀ interval ∈ back, interval ∈ grid.xIntervals) (sheet : Fin degree.value) :
    (bottomMatching edges bottom (front ++ back) all).forward sheet =
      (bottomMatching edges bottom back last).forward ((bottomMatching edges bottom front first).forward sheet) := by
  unfold bottomMatching
  rewrite [attachWith_append, Bijection.along_append]
  rfl

/-- The bottom cells of the original increasing axis read that same clear-line sheet action. -/
private theorem bottomMatching_axis (edges : EdgeBank frames)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (line : HorizontalLine polynomial ambient) (lineMember : line ∈ grid.horizontal)
    (same : line = bottom.interval.lower) :
    {first last : Rational} → (axis : IncreasingWalk grid.xIntervals first last) →
    (sheet : Fin degree.value) →
    (bottomMatching edges bottom axis.edges axis.edge_mem).forward sheet =
      (edges.along (Walks.Walk.horizontalIncreasing line lineMember axis)).forward sheet
  | _, _, .nil _, _ => rfl
  | _, _, .cons interval included tail, sheet => by
      let cell : Cell polynomial ambient := ⟨interval, bottom.interval⟩
      have own : cell ∈ grid.cells := Cell.mem_of_intervals _ _ included bottom.member
      let route := Walks.Walk.horizontalIncreasing line lineMember tail
      let edge := Walks.Edge.horizontal interval included line lineMember
      have head : (edges.sideMatching cell own .bottom).forward sheet =
          (edges.edge edge).matching.forward sheet := by
        change (edges.edge (CellBoundary.Cell.horizontalEdge cell own false)).matching.forward sheet = _
        cases same
        rfl
      change (bottomMatching edges bottom tail.edges tail.edge_mem).forward
          ((edges.sideMatching cell own .bottom).forward sheet) =
        (edges.along route).forward ((edges.edge edge).matching.forward sheet)
      exact (bottomMatching_axis edges bottom line lineMember same tail _).trans
        (congrArg (edges.along route).forward head)

/-- An increasing axis with strictly distinct endpoints has a positive number of original intervals. -/
private theorem axis_edges_positive {first last : Rational} (axis : IncreasingWalk grid.xIntervals first last)
    (strict : first < last) : 0 < axis.edges.length := by
  cases axis with
  | nil => exact (lt_irrefl _ strict).elim
  | cons interval member tail => exact Nat.zero_lt_succ tail.edges.length

end Matching

/-- The original strict horizontal prefix has the same junction sheet as the actual branch approach.

The split retains the original consecutive intervals preceding and
following the branch cell's left coordinate. The native offset is the
prefix length times the actual row width. The saved lower-left seed pays
the original lower-right sheet through the same complete bottom action.
-/
public theorem prepareBranchFramePath_bottom_prefix (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) (path : framed.BranchFramePath branch)
    (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat)
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩} (edges : EdgeBank frames)
    (bottom : AxisNeighbors.AtEndpoint framed.bank.grid.yIntervals framed.bank.ambient.yLower false)
    (seed bottomRight : Fin sheets)
    (paid : (edges.along (framed.frame.axes.horizontal framed.bank.ambient.yLower framed.frame.yLower)).forward seed =
      bottomRight) :
    let bank := framed.bank
    ∃ (preceding following : List (Interval (VerticalLine.coordinate (polynomial := curve.polynomial)
        (ambient := bank.ambient)))),
      bank.grid.xIntervals = preceding ++ following ∧ 0 < following.length ∧
      (2 ^ depth) * bank.grid.xIntervals.length - (path.1.reverse.refinedKeys depth).length =
        (2 ^ depth) * preceding.length ∧
      ∀ included, (bottomMatching edges bottom preceding included).forward seed =
        (edges.along path.1).forward bottomRight := by
  let bank := framed.bank
  let frame := framed.frame
  let target := (bank.cell branch).box.xLower
  let member := ((bank.cell branch).anchor_mem (bank.cell_mem branch)).1
  let line := AxisWalks.lookup bank.ambient.yLower bank.grid.horizontal frame.yLower
  have inside := framed.hole_interior branch
  have before : bank.ambient.xLower ≤ target := inside.left.le
  have after : target < bank.ambient.xUpper := (bank.cell branch).box.x_valid.trans_lt inside.right
  let front := AxisWalks.increasing bank.ambient.xLower target bank.grid.vertical bank.grid.vertical_ordered
    frame.xLower member before
  let back := AxisWalks.increasing target bank.ambient.xUpper bank.grid.vertical bank.grid.vertical_ordered
    member frame.xUpper (le_of_not_ge (not_le_of_gt after))
  let full := frame.axes.x
  let suffix := Walks.Walk.horizontalIncreasing line.entry line.member back
  let all := Walks.Walk.horizontalIncreasing line.entry line.member full
  let startRead := congrArg (point bank.ambient.xUpper) line.coordinate_eq
  let finishRead := congrArg (point target) line.coordinate_eq
  have axisRead : AxisWalks.walk bank.grid.vertical bank.grid.vertical_ordered bank.ambient.xUpper target
      frame.xUpper member = .backward back := by
    dsimp only [AxisWalks.walk]
    exact dite_eq_right (not_le_of_gt after)
  have pathRead : path.1 = suffix.reverse.castEndpoints startRead finishRead := by
    rewrite [path_eq, framed.prepareBranchFramePath_bottom branch]
    change (Walks.Walk.horizontalAxis line.entry line.member (AxisWalks.walk bank.grid.vertical
      bank.grid.vertical_ordered bank.ambient.xUpper target frame.xUpper member)).castEndpoints startRead finishRead = _
    rewrite [axisRead]
    rfl
  have intervals : bank.grid.xIntervals = front.edges ++ back.edges :=
    frame.axes.x_edges.symm.trans (split_axis_edges bank.grid.vertical_ordered rfl front back full rfl)
  have suffixKeys : path.1.refinedKeys depth = PreparedBoxBoundary.reverseEdges (suffix.refinedKeys depth) :=
    (congrArg (Walks.Walk.refinedKeys depth) pathRead).trans
      ((Walks.Walk.refinedKeys_castEndpoints depth suffix.reverse startRead finishRead).trans
        (Walks.Walk.refinedKeys_reverse depth suffix))
  let split (interval : Interval (VerticalLine.coordinate (polynomial := curve.polynomial)
      (ambient := bank.ambient))) :=
    PreparedBoxBoundary.horizontalEdges depth interval.lower.coordinate interval.upper.coordinate line.entry.coordinate
  have suffixCount : (path.1.reverse.refinedKeys depth).length = (2 ^ depth) * back.edges.length := by
    have forwardCount := (congrArg List.length
      (Walks.Walk.refinedKeys_horizontalIncreasing depth line.entry line.member back)).trans
      (Flatten.flatMap_length_of_constant back.edges split (2 ^ depth)
        (fun interval _ => PreparedBoxBoundary.horizontalEdges_length depth interval.lower.coordinate
          interval.upper.coordinate line.entry.coordinate))
    exact (congrArg List.length (Walks.Walk.refinedKeys_reverse depth path.1)).trans
      ((PreparedBoxBoundary.reverseEdges_length _).trans ((congrArg List.length suffixKeys).trans
        ((PreparedBoxBoundary.reverseEdges_length _).trans (forwardCount.trans (Nat.mul_comm _ _)))))
  have offset : (2 ^ depth) * bank.grid.xIntervals.length - (path.1.reverse.refinedKeys depth).length =
      (2 ^ depth) * front.edges.length := by
    rewrite [suffixCount, intervals, Append.length_append, Nat.mul_add, Nat.add_sub_cancel]
    rfl
  have lineRead : line.entry = bottom.interval.lower :=
    Pairwise.ordered_eq bank.grid.horizontal_ordered line.member
      (Interval.endpoints_mem bank.grid.horizontal bank.grid.horizontal_ordered bottom.member).1
      (line.coordinate_eq.trans bottom.endpoint_eq.symm)
  have complete : (bottomMatching edges bottom bank.grid.xIntervals (fun _ own => own)).forward seed = bottomRight :=
    (bottomMatching_congr edges bottom frame.axes.x_edges.symm _ _ seed).trans
      ((bottomMatching_axis edges bottom line.entry line.member lineRead full seed).trans
        ((edges.along_castEndpoints all (congrArg (point bank.ambient.xLower) line.coordinate_eq)
          startRead seed).symm.trans paid))
  have portions := bottomMatching_append edges bottom front.edges back.edges
    (fun interval used => intervals.symm ▸ used) front.edge_mem back.edge_mem seed
  have prefixPayment : (edges.along suffix).forward ((bottomMatching edges bottom front.edges front.edge_mem).forward
      seed) = bottomRight :=
    (bottomMatching_axis edges bottom line.entry line.member lineRead back _).symm.trans
      (portions.symm.trans ((bottomMatching_congr edges bottom intervals _ _ seed).symm.trans complete))
  have recover : (edges.along path.1).forward bottomRight = (edges.along suffix).backward bottomRight :=
    (congrArg (fun current => (edges.along current).forward bottomRight) pathRead).trans
      ((edges.along_castEndpoints suffix.reverse startRead finishRead bottomRight).trans
        (edges.along_reverse suffix bottomRight))
  refine ⟨front.edges, back.edges, intervals, axis_edges_positive back after, offset, ?_⟩
  intro _
  exact ((edges.along suffix).backward_forward _).symm.trans
    ((congrArg (edges.along suffix).backward prefixPayment).trans recover.symm)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
