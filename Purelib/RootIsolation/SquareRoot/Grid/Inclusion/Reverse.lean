module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.FromStates

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Riemann.Paths.OwnerLoopMonodromy
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
public import Purelib.RootIsolation.SquareRoot.Grid.Walk.ChainComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.BranchProducts
import Purelib.Polynomial.Geometry.Grid.AxisChainCoherence

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (HorizontalLine VerticalLine)
open Purelib.Polynomial.Geometry.Grid.Walks (Walk)
open Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank (ChainComparison)

open Purelib.Data

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib

open Purelib.RootIsolation

public section

/-! Subdivision preserves reversed connectors on both lifted sheets. The
comparison retains the finite indexed words up to certified retracing. -/

namespace Purelib.Polynomial.Geometry.Grid.Extension

open Purelib.Polynomial.Geometry.Grid.AxisChainCoherence
  (horizontalWalk_decreasing horizontalWalk_increasing verticalWalk_decreasing verticalWalk_increasing)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box} {grid :
  ClearGrid polynomial ambient}
  {frames : RootIsolation.SquareRoot.Grid.RootFrames grid} (edges : SquareRoot.Grid.RootEdgeBank frames)
    (vertices : SquareRoot.Grid.LiftedVertices.VertexBank grid)
  (reference : ∀ point, FromStates.ContainsVertex grid point →
    Riemann.Paths.OwnerLoopMonodromy.WindingOneLoop polynomial point)

include reference

section Anchored

omit reference

variable {anchor : Canonical}
variable (anchoredReference : Riemann.Paths.OwnerLoopMonodromy.WindingOneLoop polynomial anchor)
variable (anchorMember : FromStates.ContainsVertex grid anchor)

include anchoredReference anchorMember

/-- Resplitting a reversed horizontal grid walk compares to reversing its original resplitting. -/
private theorem horizontal_reverse_anchored (start finish y : Purelib.Data.Rat.Fraction.Rational)
    (first : start ∈ grid.vertical.map VerticalLine.coordinate)
    (last : finish ∈ grid.vertical.map VerticalLine.coordinate)
    (fixed : y ∈ grid.horizontal.map HorizontalLine.coordinate) :
    ChainComparison edges vertices
      (Geometry.Grid.Walks.horizontalWalk grid finish start y last first fixed)
      (Geometry.Grid.Walks.horizontalWalk grid start finish y first last fixed).reverse := by
  let line := Geometry.Grid.AxisWalks.lookup y grid.horizontal fixed
  by_cases ordered : start ≤ finish
  · let axis := Geometry.Grid.AxisWalks.increasing start finish grid.vertical grid.vertical_ordered first last ordered
    rw [AxisChainCoherence.horizontalWalk_decreasing axis line,
      AxisChainCoherence.horizontalWalk_increasing axis line]
    exact .refl _
  · let axis := Geometry.Grid.AxisWalks.increasing finish start grid.vertical grid.vertical_ordered last first
      (le_of_not_ge ordered)
    rw [AxisChainCoherence.horizontalWalk_increasing axis line,
      AxisChainCoherence.horizontalWalk_decreasing axis line]
    exact (AxisChainCoherence.RootEdgeBank.ChainComparison.reverse_reverse_anchored
      anchoredReference anchorMember _).symm

/-- Resplitting a reversed vertical grid walk compares to reversing its original resplitting. -/
private theorem vertical_reverse_anchored (x start finish : Purelib.Data.Rat.Fraction.Rational)
    (fixed : x ∈ grid.vertical.map VerticalLine.coordinate)
    (first : start ∈ grid.horizontal.map HorizontalLine.coordinate)
    (last : finish ∈ grid.horizontal.map HorizontalLine.coordinate) :
    ChainComparison edges vertices
      (Geometry.Grid.Walks.verticalWalk grid x finish start fixed last first)
      (Geometry.Grid.Walks.verticalWalk grid x start finish fixed first last).reverse := by
  let line := Geometry.Grid.AxisWalks.lookup x grid.vertical fixed
  by_cases ordered : start ≤ finish
  · let axis := Geometry.Grid.AxisWalks.increasing start finish grid.horizontal grid.horizontal_ordered first last
      ordered
    rw [AxisChainCoherence.verticalWalk_decreasing axis line,
      AxisChainCoherence.verticalWalk_increasing axis line]
    exact .refl _
  · let axis := Geometry.Grid.AxisWalks.increasing finish start grid.horizontal grid.horizontal_ordered last first
      (le_of_not_ge ordered)
    rw [AxisChainCoherence.verticalWalk_increasing axis line,
      AxisChainCoherence.verticalWalk_decreasing axis line]
    exact (AxisChainCoherence.RootEdgeBank.ChainComparison.reverse_reverse_anchored
      anchoredReference anchorMember _).symm

/-- Reversing an original affine grid segment commutes with its retained coordinate split up to chain comparison. -/
private theorem split_reverse_anchored {pathAmbient : Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial pathAmbient start finish)
    (first : FromStates.ContainsVertex grid start) (last :
      FromStates.ContainsVertex grid finish) :
    ChainComparison edges vertices
      (Geometry.Grid.Walks.splitSegment grid (Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts.ClearSegment.reverse
        segment) last first) (Geometry.Grid.Walks.splitSegment grid segment first last).reverse := by
  cases segment with
  | horizontal => exact horizontal_reverse_anchored edges vertices anchoredReference anchorMember _ _ _ _ _ _
  | vertical => exact vertical_reverse_anchored edges vertices anchoredReference anchorMember _ _ _ _ _ _

section ClearPathSplit

open Purelib.Curves.Hyperelliptic
open FromStates (ContainsPathVertices)

omit anchoredReference anchorMember in
/-- Splitting a concatenated clear path reads the original segments in order. -/
private theorem split_append {pathAmbient : Box} {a b c : Canonical}
    (first : Geometry.ClearPath polynomial pathAmbient a b) (last : Geometry.ClearPath polynomial pathAmbient b c)
    (onFirst : ContainsPathVertices grid first) (onLast : ContainsPathVertices grid last) :
    Geometry.Grid.Walks.splitPath grid (first.append last)
      (ContainsPathVertices.append grid first last onFirst onLast) =
      (Geometry.Grid.Walks.splitPath grid first onFirst).append (Geometry.Grid.Walks.splitPath grid last onLast) := by
  induction first with
  | nil => rfl
  | cons segment tail ih =>
    let head := Geometry.Grid.Walks.splitSegment grid segment onFirst.1
      (ContainsPathVertices.start grid tail onFirst.2)
    let rest := Geometry.Grid.Walks.splitPath grid tail onFirst.2
    let suffix := Geometry.Grid.Walks.splitPath grid last onLast
    change head.append (Geometry.Grid.Walks.splitPath grid (tail.append last)
      (ContainsPathVertices.append grid tail last onFirst.2 onLast)) = (head.append rest).append suffix
    exact (congrArg head.append (ih last onFirst.2 onLast)).trans (Walk.append_assoc head rest suffix).symm

/-- Splitting the literal reversed clear path compares to reversal of its original split on both sheets.

The same retained clear segments and grid memberships supply the two walks.
Reversal changes the traversal order and orientations of their indexed edges.
-/
theorem splitPath_reverse_anchored {pathAmbient : Box} {start finish : Canonical}
    (path : Geometry.ClearPath polynomial pathAmbient start finish)
    (forward : ContainsPathVertices grid path)
    (backward : ContainsPathVertices grid (Branches.BranchCutLifts.ClearPath.reverse path)) :
    ChainComparison edges vertices
      (Geometry.Grid.Walks.splitPath grid (Branches.BranchCutLifts.ClearPath.reverse path) backward)
      (Geometry.Grid.Walks.splitPath grid path forward).reverse := by
  induction path with
  | nil => exact .refl _
  | @cons start middle finish segment tail ih =>
    let onMiddle := ContainsPathVertices.start grid tail forward.2
    let turned := Branches.BranchCutLifts.ClearSegment.reverse segment
    let reversedTail := Branches.BranchCutLifts.ClearPath.reverse tail
    let last := (Geometry.ClearPath.cons turned (.nil start))
    have oldTail := ContainsPathVertices.reverse grid tail forward.2
    have oldLast : ContainsPathVertices grid last := ⟨onMiddle, forward.1⟩
    change ChainComparison edges vertices
      (Geometry.Grid.Walks.splitPath grid (reversedTail.append last)
        (ContainsPathVertices.append grid reversedTail last oldTail oldLast)) _
    rw [split_append reversedTail last oldTail oldLast]
    let firstWalk := Geometry.Grid.Walks.splitSegment grid segment forward.1 onMiddle
    let tailWalk := Geometry.Grid.Walks.splitPath grid tail forward.2
    let lastWalk := Geometry.Grid.Walks.splitSegment grid turned onMiddle forward.1
    change ChainComparison edges vertices
      ((Geometry.Grid.Walks.splitPath grid reversedTail oldTail).append (lastWalk.append (.nil start)))
      (firstWalk.append tailWalk).reverse
    rw [Walk.append_nil, Walk.reverse_append]
    exact (ih forward.2 oldTail).append
      (split_reverse_anchored edges vertices anchoredReference anchorMember segment forward.1 onMiddle)

end ClearPathSplit

namespace CoordinateInclusion

variable {original : ClearGrid polynomial ambient} (included :
  Geometry.Grid.Extension.CoordinateInclusion original grid)

/-- Resplitting a reversed retained grid walk compares to the reverse of its original resplitting. -/
theorem resplit_reverse_anchored {start finish : Canonical} (walk : Walk original start
  finish)
    (first : FromStates.ContainsVertex original start) (last :
      FromStates.ContainsVertex original finish) :
    ChainComparison edges vertices
      (included.resplit walk.reverse first) (included.resplit walk last).reverse := by
  induction walk with
  | nil => exact .refl _
  | @cons start middle finish edge tail ih =>
      have reversed : (Walk.cons edge tail).reverse = tail.reverse.append (.cons edge.reverse (.nil
        start)) :=
        Walk.reverseOnto_eq_append tail (.cons edge.reverse (.nil start))
      rw [reversed, included.resplit_append _ _ edge.vertices.2 first]
      change ChainComparison edges vertices
        ((included.resplit tail.reverse edge.vertices.2).append
          ((Geometry.Grid.Walks.splitSegment grid (Curves.Hyperelliptic.Branches.BranchCutLifts.ClearSegment.reverse
            edge.segment) (included.vertex edge.vertices.2) (included.vertex first)).append (.nil start)))
        (((Geometry.Grid.Walks.splitSegment grid edge.segment (included.vertex first) (included.vertex
          edge.vertices.2)).append
          (included.resplit tail last)).reverse)
      rw [Walk.append_nil,
        Walk.reverse_append]
      exact (ih edge.vertices.2 last).append (Geometry.Grid.Extension.split_reverse_anchored
        edges vertices anchoredReference anchorMember edge.segment
        (included.vertex first) (included.vertex edge.vertices.2))

/-- Resplitting a stem-based loop compares to basing the resplit loop at the resplit original stem. -/
theorem resplit_based_anchored {start finish : Canonical} (stem : Walk original start finish)
    (loop : Walk original finish finish) (first : FromStates.ContainsVertex
      original start) (last : FromStates.ContainsVertex original finish) :
    ChainComparison edges vertices
      (included.resplit (stem.based loop) first)
      ((included.resplit stem last).based (included.resplit loop last)) := by
  change ChainComparison edges vertices (included.resplit (stem.append
    (loop.append stem.reverse)) first) _
  rw [included.resplit_append _ _ last first, included.resplit_append _ _ last first]
  exact (ChainComparison.refl _).append
    ((ChainComparison.refl _).append (included.resplit_reverse_anchored edges
      vertices anchoredReference anchorMember stem first last))

end CoordinateInclusion

end Anchored

namespace CoordinateInclusion

variable {original : ClearGrid polynomial ambient} (included :
  Geometry.Grid.Extension.CoordinateInclusion original grid)

/-- Resplitting a reversed retained grid walk compares to the reverse of its original resplitting. -/
theorem resplit_reverse {start finish : Canonical} (walk : Walk original start
  finish)
    (first : FromStates.ContainsVertex original start) (last :
      FromStates.ContainsVertex original finish) :
    ChainComparison edges vertices
      (included.resplit walk.reverse first) (included.resplit walk last).reverse :=
  included.resplit_reverse_anchored edges vertices (reference start (included.vertex first))
    (included.vertex first) walk first last

/-- Resplitting a stem-based loop compares to basing the resplit loop at the resplit original stem. -/
theorem resplit_based {start finish : Canonical} (stem : Walk original start finish)
    (loop : Walk original finish finish) (first : FromStates.ContainsVertex
      original start) (last : FromStates.ContainsVertex original finish) :
    ChainComparison edges vertices
      (included.resplit (stem.based loop) first)
      ((included.resplit stem last).based (included.resplit loop last)) :=
  included.resplit_based_anchored edges vertices (reference start (included.vertex first))
    (included.vertex first) stem loop first last

end CoordinateInclusion
end Purelib.Polynomial.Geometry.Grid.Extension
