module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Refinement
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Geometry.Rational.Box.Gaussian.Corners

/-!
# Dyadic corner coordinates in the original axis words

A corner of an actual subdivided leaf lies at an endpoint of the retained
dyadic interval in each coordinate direction. No point location or
alternate subdivision is needed.
-/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open PreparedBoxPartitions (cells child cornerPoints mem_cells_succ)

/-- A leaf corner has one of the two original endpoint readings on each axis. -/
private theorem corner_axes (box : Box) {point : Gaussian.Basic.Canonical}
    (corner : point ∈ [Corners.lowerLeft box, Corners.lowerRight box, Corners.upperRight box, Corners.upperLeft box]) :
    (box.xLower = point.re ∨ box.xUpper = point.re) ∧ (box.yLower = point.im ∨ box.yUpper = point.im) := by
  rcases Membership.mem_cons.mp corner with same | remaining
  · cases same
    exact ⟨.inl rfl, .inl rfl⟩
  rcases Membership.mem_cons.mp remaining with same | remaining
  · cases same
    exact ⟨.inr rfl, .inl rfl⟩
  rcases Membership.mem_cons.mp remaining with same | remaining
  · cases same
    exact ⟨.inr rfl, .inr rfl⟩
  have same := Membership.mem_singleton.mp remaining
  cases same
  exact ⟨.inl rfl, .inr rfl⟩

/-- An original horizontal leaf endpoint persists in the same ordered horizontal subdivision at its row. -/
private theorem horizontal_leaf_endpoint (depth : Nat) (box leaf : Box) (point : Gaussian.Basic.Canonical)
    (member : leaf ∈ cells depth box) (endpoint : leaf.xLower = point.re ∨ leaf.xUpper = point.re) :
    ∃ edge ∈ horizontalEdges depth box.xLower box.xUpper point.im, edge.1 = point ∨ edge.2 = point := by
  induction depth generalizing box with
  | zero =>
      have same : leaf = box := Membership.mem_singleton.mp member
      cases same
      refine ⟨(⟨leaf.xLower, point.im⟩, ⟨leaf.xUpper, point.im⟩), List.mem_cons_self, ?_⟩
      exact endpoint.elim (fun same => .inl (Gaussian.Basic.ext same rfl))
        (fun same => .inr (Gaussian.Basic.ext same rfl))
  | succ depth previous =>
      obtain ⟨right, top, below⟩ := mem_cells_succ.mp member
      obtain ⟨edge, subedge, atPoint⟩ := previous (child box right top) below
      refine ⟨edge, ?_, atPoint⟩
      cases right
      · exact Membership.mem_append.mpr (.inl subedge)
      · exact Membership.mem_append.mpr (.inr subedge)

/-- An original vertical leaf endpoint persists in the same ordered vertical subdivision at its column. -/
private theorem vertical_leaf_endpoint (depth : Nat) (box leaf : Box) (point : Gaussian.Basic.Canonical)
    (member : leaf ∈ cells depth box) (endpoint : leaf.yLower = point.im ∨ leaf.yUpper = point.im) :
    ∃ edge ∈ verticalEdges depth point.re box.yLower box.yUpper, edge.1 = point ∨ edge.2 = point := by
  induction depth generalizing box with
  | zero =>
      have same : leaf = box := Membership.mem_singleton.mp member
      cases same
      refine ⟨(⟨point.re, leaf.yLower⟩, ⟨point.re, leaf.yUpper⟩), List.mem_cons_self, ?_⟩
      exact endpoint.elim (fun same => .inl (Gaussian.Basic.ext rfl same))
        (fun same => .inr (Gaussian.Basic.ext rfl same))
  | succ depth previous =>
      obtain ⟨right, top, below⟩ := mem_cells_succ.mp member
      obtain ⟨edge, subedge, atPoint⟩ := previous (child box right top) below
      refine ⟨edge, ?_, atPoint⟩
      cases top
      · exact Membership.mem_append.mpr (.inl subedge)
      · exact Membership.mem_append.mpr (.inr subedge)

/-- A retained leaf corner is an endpoint of an original subedge in its horizontal and vertical dyadic words.

The two words use the point's actual row and column. The witnesses keep
the original subdivision depth and are independent of which incident
leaf originally supplied the corner.
-/
public theorem cornerPoint_endpoints (depth : Nat) (box : Box) (point : Gaussian.Basic.Canonical)
    (member : point ∈ cornerPoints depth box) :
    (∃ edge ∈ horizontalEdges depth box.xLower box.xUpper point.im, edge.1 = point ∨ edge.2 = point) ∧
      (∃ edge ∈ verticalEdges depth point.re box.yLower box.yUpper, edge.1 = point ∨ edge.2 = point) := by
  obtain ⟨leaf, retained, corner⟩ := Flatten.mem_flatMap.mp member
  have axes := corner_axes leaf corner
  exact ⟨horizontal_leaf_endpoint depth box leaf point retained axes.1,
    vertical_leaf_endpoint depth box leaf point retained axes.2⟩

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
