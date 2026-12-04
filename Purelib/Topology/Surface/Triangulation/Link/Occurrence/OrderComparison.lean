module

public import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Data.List.Nodup
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega

/-! # Comparing original occurrence-link orders

Closed exhaustive links at the same original vertex use the same successor.
The comparison retains their actual ordered corner and crossing paths.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation.Incidence
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : OccurrenceIncidence gluing}
  {vertex : Fin vertexCount} {leftOrder rightOrder : LinkOrder owner}

/-- Each original corner at the checked vertex occurs in the retained link order. -/
theorem member_of_vertex (link : checked.VertexLink vertex leftOrder) (corner : Corner owner)
    (incident : corner.vertex = vertex) : corner ∈ leftOrder.corners := by
  have covered := link.covered corner.code
  unfold LinkOrder.Covered at covered
  rewrite [Corner.ofCode_code] at covered
  exact covered incident

/-- Two exhaustive duplicate-free occurrence orders at one original vertex have the same finite length. -/
theorem length_eq (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) : leftOrder.corners.length = rightOrder.corners.length := by
  apply Nat.le_antisymm
  · exact Nodup.nodup_length_le_of_mem left.unique right.unique
      (fun corner member => right.member_of_vertex corner (left.member_vertex corner member))
  · exact Nodup.nodup_length_le_of_mem right.unique left.unique
      (fun corner member => left.member_of_vertex corner (right.member_vertex corner member))

end Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

end

public section

namespace Purelib.Topology.Surface.Triangulation.Incidence.Path

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : OccurrenceIncidence gluing}

/-- Paths from the same original corner and with equal finite lengths have the same ordered targets.

Each source slot identifies its original cell and orientation, hence also the
next corner. Induction follows the two retained paths without identifying their
independent proofs or assuming their orders definitionally equal. -/
theorem targets_eq_of_length {first last otherLast : Corner owner}
    (left : Path checked first last) (right : Path checked first otherLast)
    (length_eq : left.sources.length = right.sources.length) : left.targets = right.targets := by
  induction left generalizing otherLast with
  | nil corner =>
      cases right with
      | nil => rfl
      | cons crossing tail => cases length_eq
  | cons crossing tail ih =>
      cases right with
      | nil => cases length_eq
      | cons other rest =>
          have slots := crossing.slot_eq.symm.trans other.slot_eq
          have entries := Slot.interior.inj slots
          have sameTarget := congrArg₂
            (fun cell reversed => (checked.corner (.interior cell (!reversed))).next)
            entries.1 entries.2
          have next_eq := crossing.target_eq.symm.trans (sameTarget.trans other.target_eq)
          cases next_eq
          exact congrArg (List.cons _) (ih rest (Nat.succ.inj length_eq))

end Purelib.Topology.Surface.Triangulation.Incidence.Path

end

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation.Incidence
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : OccurrenceIncidence gluing}
  {vertex : Fin vertexCount} {leftOrder rightOrder : LinkOrder owner}

/-- Locate the other link's first original corner in the first closed path. -/
@[expose] def comparisonCut (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) (closed : leftOrder.closed = true) :
    (left.closedPath closed).Cut right.first :=
  (left.closedPath closed).cutAtSource right.first (by
    rewrite [left.closedPath_sources closed]
    exact left.member_of_vertex right.first (right.atVertex ⟨0, right.length_pos⟩))

/-- Rebase the first original closed path at the second link's first corner.

The selected original crossing and both retained path pieces are reused; the
suffix precedes the prefix and no crossing is recomputed. -/
@[expose] def rebase (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) (closed : leftOrder.closed = true) :
    Path checked right.first right.first :=
  let cut := left.comparisonCut right closed
  .cons cut.crossing (cut.after.append cut.before)

/-- The first order is the actual retained cut prefix followed by its selected corner and suffix. -/
theorem cut_sources (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) (closed : leftOrder.closed = true) :
    leftOrder.corners = (left.comparisonCut right closed).before.sources ++
      right.first :: (left.comparisonCut right closed).after.sources := by
  have retained := congrArg Path.sources (left.comparisonCut right closed).original_eq
  rewrite [left.closedPath_sources closed, Path.sources_append] at retained
  exact retained

/-- Rebasing preserves the number of actual original crossings. -/
theorem rebase_length (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) (closed : leftOrder.closed = true) :
    (left.rebase right closed).sources.length = leftOrder.corners.length := by
  rewrite [left.cut_sources right closed]
  change (right.first :: ((left.comparisonCut right closed).after.append
    (left.comparisonCut right closed).before).sources).length = _
  rewrite [Path.sources_append, List.length_cons, Append.length_append,
    Append.length_append, List.length_cons]
  omega0

/-- The rebased first path and the second closed path have the same actual ordered targets. -/
theorem rebase_targets (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) (leftClosed : leftOrder.closed = true)
    (rightClosed : rightOrder.closed = true) :
    (left.rebase right leftClosed).targets = (right.closedPath rightClosed).targets := by
  apply Path.targets_eq_of_length
  rewrite [left.rebase_length right leftClosed, right.closedPath_sources rightClosed]
  exact left.length_eq right

/-- The same cut gives a cyclic rebase of the two original checked corner words. -/
theorem cyclic_sources (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) (leftClosed : leftOrder.closed = true)
    (rightClosed : rightOrder.closed = true) :
    ∃ before after, leftOrder.corners = before ++ after ∧ rightOrder.corners = after ++ before := by
  let cut := left.comparisonCut right leftClosed
  refine ⟨cut.before.sources, right.first :: cut.after.sources, left.cut_sources right leftClosed, ?_⟩
  have same := (left.rebase right leftClosed).sources_targets
  rewrite [left.rebase_targets right leftClosed rightClosed] at same
  have other := (right.closedPath rightClosed).sources_targets
  have sourceEq : (left.rebase right leftClosed).sources = (right.closedPath rightClosed).sources :=
    Append.append_cancel_right _ _ _ (same.trans other.symm)
  rewrite [right.closedPath_sources rightClosed] at sourceEq
  have rebased : (left.rebase right leftClosed).sources =
      (right.first :: cut.after.sources) ++ cut.before.sources := by
    change right.first :: (cut.after.append cut.before).sources = _
    rewrite [Path.sources_append]
    rfl
  exact sourceEq.symm.trans rebased

/-- The rebased path reads the same original ordered cells and orientations as the other closed link. -/
theorem rebase_crossings (left : checked.VertexLink vertex leftOrder)
    (right : checked.VertexLink vertex rightOrder) (leftClosed : leftOrder.closed = true)
    (rightClosed : rightOrder.closed = true) :
    (left.rebase right leftClosed).crossings = (right.closedPath rightClosed).crossings :=
  Path.crossings_eq_of_targets _ _ (left.rebase_targets right leftClosed rightClosed)

end Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

end
