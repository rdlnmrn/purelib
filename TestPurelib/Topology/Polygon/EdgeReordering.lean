module

import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! Primitive-reading reconstruction retains duplicate directed occurrences.
Loops and opposite pairs demonstrate why geometric reducedness is required
before reading equality can certify an occurrence reordering. -/

namespace TestPurelib.Topology.Polygon.EdgeReordering

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes

/-- Two original directions on disjoint pairs of finite vertices. -/
private def first : OrientedEdge 4 := ⟨0, 1⟩

/-- The other original direction on the same four-vertex bank. -/
private def second : OrientedEdge 4 := ⟨2, 3⟩

/-- Reconstructing an occurrence reordering preserves both copies of a repeated original direction. -/
private theorem repeated_direction : EdgeReordering [first, first, second] [second, first, first] := by
  have nonloop (edges : List (OrientedEdge 4))
      (supported : ∀ edge ∈ edges, edge = first ∨ edge = second) :
      ∀ edge ∈ edges, edge.start ≠ edge.finish := by
    intro edge member
    rcases supported edge member with same | same
    · subst edge; decide
    · subst edge; decide
  have leftSupported : ∀ edge ∈ [first, first, second], edge = first ∨ edge = second := by
    intro edge member
    rcases Membership.mem_cons.mp member with same | remaining
    · exact .inl same
    · rcases Membership.mem_cons.mp remaining with same | remaining
      · exact .inl same
      · exact .inr (Membership.mem_singleton.mp remaining)
  have rightSupported : ∀ edge ∈ [second, first, first], edge = first ∨ edge = second := by
    intro edge member
    rcases Membership.mem_cons.mp member with same | remaining
    · exact .inr same
    · rcases Membership.mem_cons.mp remaining with same | remaining
      · exact .inl same
      · exact .inl (Membership.mem_singleton.mp remaining)
  apply EdgeReordering.of_readings _ _ (nonloop _ leftSupported) (nonloop _ rightSupported)
    (by decide) (by decide)
  intro points
  let firstReading := edgeArea (points first.start) (points first.finish)
  let secondReading := edgeArea (points second.start) (points second.finish)
  change firstReading + (firstReading + (secondReading + 0)) =
    secondReading + (firstReading + (firstReading + 0))
  ring0

/-- A loop has zero primitive reading for every actual primitive family. -/
private theorem loop_reading (points : Fin 2 → PrimitivePoint) :
    edgeListArea points [⟨0, 0⟩] = edgeListArea points [] := by
  change edgeArea (points 0) (points 0) + 0 = 0
  rewrite [edgeArea_self]
  exact Gaussian.Basic.add_zero 0

/-- Zero primitive readings alone cannot discard an original loop occurrence. -/
private theorem loop_not_reordering : ¬ EdgeReordering ([⟨0, 0⟩] : List (OrientedEdge 2)) [] := by
  intro ordering
  exact Nat.noConfusion ordering.length_eq

/-- An original edge and its opposite have zero total reading for every actual primitive family. -/
private theorem opposite_pair_reading (points : Fin 2 → PrimitivePoint) :
    edgeListArea points [⟨0, 1⟩, ⟨1, 0⟩] = edgeListArea points [] := by
  change edgeArea (points 0) (points 1) + (edgeArea (points 1) (points 0) + 0) = 0
  rewrite [edgeArea_reverse]
  ring0

/-- Zero readings cannot discard an original opposite pair through an occurrence reordering. -/
private theorem opposite_pair_not_reordering :
    ¬ EdgeReordering ([⟨0, 1⟩, ⟨1, 0⟩] : List (OrientedEdge 2)) [] := by
  intro ordering
  exact Nat.noConfusion ordering.length_eq

end TestPurelib.Topology.Polygon.EdgeReordering
