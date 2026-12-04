module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Focused
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Cover
import Purelib.Geometry.Rational.Box.Neighborhood
import Purelib.Data.Nat.Order
import Purelib.Tactic.QuotientFreeOmega

/-! # Check only the needed original inverse target rectangles within a finite work budget -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells child)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (LinkOrder)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {ambient : Box}

/-- The exact original target rectangle at one cyclic chart axis. -/
public abbrev ChartCell (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (axis : Fin 3) (box : RayBox) :=
  GridCell (chartEquation axis equation) (chartPartition axis partition).partition
    orders (fun vertex => chartPoint axis (points vertex)) box

/-- The actual focused inspection of a rectangle at its own midpoint.

The depth-zero focus retains the entire submitted rectangle. Its typed
height check can select a second original rational ray inside the same
rectangle, using the focused checker's existing retry rules.
-/
public abbrev CellMidpoint (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (axis : Fin 3) (box : RayBox) (request : Rational) (matchHeightIndex checkIndependentCount : Bool) :=
  FocusedOutcome equation partition orders points box axis ⟨box.midpoint.re, box.midpoint.im⟩ 0
    request matchHeightIndex checkIndependentCount

variable {equation : Sparse Rational 3} {partition : ambient.Partition}
  {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}
  {axis : Fin 3} {request : Rational} {matchHeightIndex checkIndependentCount : Bool} {box : RayBox}

/-- Any depth-zero original occurrence is the entire original rectangle. -/
private theorem zero_occurrence (box : RayBox) (index : Fin (cells 0 box).length) :
    (cells 0 box).get index = box := by
  have zero : index.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt)
  have same : index = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext zero
  rw [same]
  rfl

/-- Read the actual checked inverse entry at its unchanged original rectangle. -/
public def CellMidpoint.entry
    (saved : CellMidpoint equation partition orders points axis box request matchHeightIndex checkIndependentCount) :
    Option (ChartCell equation partition orders points axis box) :=
  match saved with
  | .outside _ => none
  | .inspected focused =>
    let same := focused.targetCell.box_eq.trans (zero_occurrence box focused.targetCell.index)
    same ▸ focused.entry

set_option genInjectivity false in
/-- The checked search on one original chart, indexed by its remaining subdivision depth.

Accepted rectangles terminate the branch. A rejected attempted
rectangle retains the complete midpoint and retry outcomes; its children,
if visited, are the same ordered original dyadic quadrants.
-/
public inductive AdaptiveScan (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (axis : Fin 3) (request : Rational) (matchHeightIndex checkIndependentCount : Bool) :
    Nat → RayBox → Type 1 where
  /-- No inspection was started on this rectangle because the work allowance was exhausted. -/
  | budget {depth : Nat} {box : RayBox} :
      AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount depth box
  /-- The existing original inverse check accepted the whole rectangle. -/
  | accepted {depth : Nat} {box : RayBox}
      (attempt : CellMidpoint equation partition orders points axis box request matchHeightIndex checkIndependentCount)
      (entry : ChartCell equation partition orders points axis box) (selected : attempt.entry = some entry) :
      AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount depth box
  /-- The original rectangle reached a typed rejection and its allowed depth is exhausted. -/
  | depthLimit {box : RayBox}
      (attempt : CellMidpoint equation partition orders points axis box request matchHeightIndex checkIndependentCount)
      (rejected : attempt.entry = none) :
      AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount 0 box
  /-- The original attempted rectangle was rejected, and its four children retain their own bounded scans. -/
  | split {depth : Nat} {box : RayBox}
      (attempt : CellMidpoint equation partition orders points axis box request matchHeightIndex checkIndependentCount)
      (rejected : attempt.entry = none)
      (lowerLeft : AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount
        depth (child box false false))
      (lowerRight : AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount
        depth (child box true false))
      (upperLeft : AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount
        depth (child box false true))
      (upperRight : AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount
        depth (child box true true)) :
      AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount (depth + 1) box

namespace AdaptiveScan

/-- Count each attempted rectangle once, even when the original checker retries its ray. -/
public def checked : {depth : Nat} → {box : RayBox} →
    AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount depth box → Nat
  | _, _, .budget => 0
  | _, _, .accepted _ _ _ | _, _, .depthLimit _ _ => 1
  | _, _, .split _ _ ll lr ul ur => 1 + (ll.checked + lr.checked + ul.checked + ur.checked)

/-- Read the actual checked entries and omitted rectangles in the same original quadtree order. -/
public def cover : {depth : Nat} → {box : RayBox} →
    AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount depth box →
    TargetCover (chartEquation axis equation) (chartPartition axis partition).partition
      orders (fun vertex => chartPoint axis (points vertex)) box
  | _, _, .budget | _, _, .depthLimit _ _ => .leaf none
  | _, _, .accepted _ entry _ => .leaf (some entry)
  | _, _, .split _ _ ll lr ul ur => .split ll.cover lr.cover ul.cover ur.cover

/-- The exact assembled cover does not exceed the scan's original subdivision depth. -/
public theorem cover_depth_le {depth : Nat}
    (saved : AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount
      depth box) :
    saved.cover.depth ≤ depth := by
  induction saved with
  | budget =>
    rw [cover, TargetCover.depth_leaf]
    exact Nat.zero_le _
  | accepted _ _ _ =>
    rw [cover, TargetCover.depth_leaf]
    exact Nat.zero_le _
  | depthLimit _ _ => rw [cover, TargetCover.depth_leaf]
  | split _ _ ll lr ul ur hl hr hu hv =>
    rw [cover, TargetCover.depth_split]
    have lower := Data.Nat.Order.max_le hl hr
    have upper := Data.Nat.Order.max_le hu hv
    exact Nat.succ_le_succ (Data.Nat.Order.max_le lower upper)

end AdaptiveScan

set_option genInjectivity false in
/-- An original target scan and the exact work capacity still unused. -/
public structure AdaptiveInspection (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (axis : Fin 3) (request : Rational) (matchHeightIndex checkIndependentCount : Bool)
    (depth work : Nat) (box : RayBox) where
  /-- All original attempts on this exact rectangle and its visited children. -/
  scan : AdaptiveScan equation partition orders points axis request matchHeightIndex checkIndependentCount depth box
  /-- Remaining work allowance for further original rectangles. -/
  remaining : Nat
  /-- Each attempted rectangle consumes exactly one unit, including its optional same-cell retry. -/
  accounted : scan.checked + remaining = work

/-- Run bounded adaptive midpoint inspection in the original lower-left to upper-right order.

The depth caps subdivision. The work allowance counts original attempted
rectangles, each with at most its existing same-cell retry. A rejected
parent passes unused allowance sequentially to its four original
children. Unvisited and rejected rectangles stay typed in the returned
scan, and no complete uniform level is constructed.
-/
public def inspectAdaptive (equation : Sparse Rational 3) (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (axis : Fin 3) (request : Rational) (matchHeightIndex checkIndependentCount : Bool) :
    (depth work : Nat) → (box : RayBox) →
    AdaptiveInspection equation partition orders points axis request matchHeightIndex checkIndependentCount
      depth work box
  | depth, 0, box => ⟨.budget, 0, rfl⟩
  | depth, work + 1, box =>
    let ray : Point Rational := ⟨box.midpoint.re, box.midpoint.im⟩
    let attempt : CellMidpoint equation partition orders points axis box request
        matchHeightIndex checkIndependentCount :=
      inspectFocused equation partition orders points box axis ray 0 request matchHeightIndex checkIndependentCount
    match chosen : attempt.entry with
    | some entry => ⟨.accepted attempt entry chosen, work, (Nat.add_comm 1 work)⟩
    | none =>
      match depth with
      | 0 => ⟨.depthLimit attempt chosen, work, (Nat.add_comm 1 work)⟩
      | depth + 1 =>
        let ll := inspectAdaptive equation partition orders points axis request matchHeightIndex checkIndependentCount
          depth work (child box false false)
        let lr := inspectAdaptive equation partition orders points axis request matchHeightIndex checkIndependentCount
          depth ll.remaining (child box true false)
        let ul := inspectAdaptive equation partition orders points axis request matchHeightIndex checkIndependentCount
          depth lr.remaining (child box false true)
        let ur := inspectAdaptive equation partition orders points axis request matchHeightIndex checkIndependentCount
          depth ul.remaining (child box true true)
        ⟨.split attempt chosen ll.scan lr.scan ul.scan ur.scan, ur.remaining, by
          have lowerLeft := ll.accounted
          have lowerRight := lr.accounted
          have upperLeft := ul.accounted
          have upperRight := ur.accounted
          change 1 + (ll.scan.checked + lr.scan.checked + ul.scan.checked + ur.scan.checked) + ur.remaining =
            work + 1
          omega0⟩
termination_by structural depth => depth

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid
