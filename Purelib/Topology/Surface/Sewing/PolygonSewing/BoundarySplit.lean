module

public import Purelib.Topology.Surface.Sewing.SewingSearch
public import Purelib.Topology.Mesh.EdgeCancellation.PairedBoundary
import Purelib.Data.List.Append
import Purelib.Data.List.Membership

/-! Exact selected split pieces and declared opposite-pair remainders are
read from the original retained boundary, without another cancellation scan. -/

namespace Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes.BoundarySplit

open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes (OrientedEdge EdgeReordering)
open Purelib.Topology.Mesh

universe u

/-- A unique displayed seam determines the same original prefix and suffix of its boundary. -/
private theorem unique_pieces {Item : Type u} (edge : Item) :
    (before after otherBefore otherAfter : List Item) →
      edge ∉ before → edge ∉ after →
      before ++ edge :: after = otherBefore ++ edge :: otherAfter →
      before = otherBefore ∧ after = otherAfter
  | [], after, [], otherAfter, _before, _after, same =>
      ⟨rfl, (List.cons.inj same).2⟩
  | [], after, _head :: tail, otherAfter, _before, freshAfter, same => by
      have tailRead : after = tail ++ edge :: otherAfter := (List.cons.inj same).2
      have retained : edge ∈ tail ++ edge :: otherAfter :=
        Membership.mem_append.mpr (Or.inr (List.Mem.head otherAfter))
      exact (freshAfter (Eq.mpr (congrArg (fun word => edge ∈ word) tailRead) retained)).elim
  | head :: tail, after, [], _otherAfter, freshBefore, _after, same => by
      have headRead : head = edge := (List.cons.inj same).1
      exact (freshBefore (Membership.mem_cons.mpr (Or.inl headRead.symm))).elim
  | head :: tail, after, otherHead :: otherTail, otherAfter, freshBefore, freshAfter, same => by
      have tails := unique_pieces edge tail after otherTail otherAfter
        (fun member => freshBefore (List.mem_cons_of_mem head member)) freshAfter (List.cons.inj same).2
      exact ⟨congrArg₂ List.cons (List.cons.inj same).1 tails.1, tails.2⟩

/-- A unique displayed occurrence fixes all retained pieces of any split selecting that same edge.

The exact boundary equation and absence of the seam from the two displayed
pieces identify its original occurrence, including its executable position.
-/
public theorem fields_of_unique {count : Nat} {boundary : List (OrientedEdge count)}
    (split : BoundarySplit boundary) (before : List (OrientedEdge count))
    (edge : OrientedEdge count) (after : List (OrientedEdge count))
    (equation : boundary = before ++ edge :: after) (selected : split.edge = edge)
    (freshBefore : edge ∉ before) (freshAfter : edge ∉ after) :
    split.before = before ∧ split.edge = edge ∧ split.after = after := by
  have displayed : before ++ edge :: after = split.before ++ edge :: split.after :=
    equation.symm.trans (split.equation.trans
      (congrArg (fun actual => split.before ++ actual :: split.after) selected))
  have pieces := unique_pieces edge before after split.before split.after freshBefore freshAfter displayed
  exact ⟨pieces.1.symm, selected, pieces.2.symm⟩

/-- The original first-occurrence selector reads the exact unique displayed prefix, edge and suffix. -/
public theorem of_mem_fields {count : Nat} {boundary : List (OrientedEdge count)}
    (edge : OrientedEdge count) (member : edge ∈ boundary)
    (before after : List (OrientedEdge count)) (equation : boundary = before ++ edge :: after)
    (freshBefore : edge ∉ before) (freshAfter : edge ∉ after) :
    (of_mem edge boundary member).val.before = before ∧
      (of_mem edge boundary member).val.edge = edge ∧
      (of_mem edge boundary member).val.after = after :=
  fields_of_unique (of_mem edge boundary member).val before edge after equation
    (of_mem edge boundary member).property freshBefore freshAfter

/-- The same selected occurrence has exactly its displayed original executable boundary position. -/
public theorem of_mem_position {count : Nat} {boundary : List (OrientedEdge count)}
    (edge : OrientedEdge count) (member : edge ∈ boundary)
    (before after : List (OrientedEdge count)) (equation : boundary = before ++ edge :: after)
    (freshBefore : edge ∉ before) (freshAfter : edge ∉ after) :
    (of_mem edge boundary member).val.before.length = before.length :=
  congrArg List.length (of_mem_fields edge member before after equation freshBefore freshAfter).1

/-- The same unique selected occurrence reads its actual cyclic remainder in the original suffix-prefix order. -/
public theorem of_mem_rest {count : Nat} {boundary : List (OrientedEdge count)}
    (edge : OrientedEdge count) (member : edge ∈ boundary)
    (before after : List (OrientedEdge count)) (equation : boundary = before ++ edge :: after)
    (freshBefore : edge ∉ before) (freshAfter : edge ∉ after) :
    (of_mem edge boundary member).val.rest = after ++ before :=
  congrArg₂ List.append (of_mem_fields edge member before after equation freshBefore freshAfter).2.2
    (of_mem_fields edge member before after equation freshBefore freshAfter).1

/-- Removing two actual opposite occurrences reorders precisely their same remaining cyclic word before the pair.

The second selected split belongs to the first actual cyclic remainder.
Both original occurrence orderings are retained; only the two displayed
seam occurrences move behind that same final remainder.
-/
public theorem two_rests_ordering {count : Nat} {boundary : List (OrientedEdge count)}
    (first : BoundarySplit boundary) (second : BoundarySplit first.rest)
    (opposite : second.edge = first.edge.reverse) :
    EdgeReordering boundary (second.rest ++ [first.edge, first.edge.reverse]) := by
  have original := first.ordering.trans (EdgeReordering.cons first.edge second.ordering)
  have paired : EdgeReordering boundary (first.edge :: first.edge.reverse :: second.rest) :=
    Eq.mp (congrArg (fun edge => EdgeReordering boundary (first.edge :: edge :: second.rest)) opposite) original
  have move := EdgeCancellation.EdgeReordering.append_swap
    [first.edge, first.edge.reverse] second.rest []
  have before : ([first.edge, first.edge.reverse] ++ second.rest) ++ [] =
      first.edge :: first.edge.reverse :: second.rest := Append.append_nil _
  have after : (second.rest ++ [first.edge, first.edge.reverse]) ++ [] =
      second.rest ++ [first.edge, first.edge.reverse] := Append.append_nil _
  exact paired.trans (Eq.mp (congrArg₂ EdgeReordering before after) move)

/-- The original two-rest ordering has the exact parenthesization of the retained paired-boundary constructor. -/
private theorem paired_input_ordering {count : Nat} {boundary : List (OrientedEdge count)}
    (first : BoundarySplit boundary) (second : BoundarySplit first.rest)
    (opposite : second.edge = first.edge.reverse) :
    EdgeReordering boundary
      (second.rest ++ [first.edge] ++ [first.edge].reverse.map OrientedEdge.reverse) :=
  Eq.mp (congrArg (EdgeReordering boundary)
    (Append.append_assoc second.rest [first.edge] [first.edge.reverse]).symm)
      (two_rests_ordering first second opposite)

/-- Declare the same selected opposite pair cancelled while retaining its exact reduced two-rest boundary.

The original paired-boundary constructor uses the actual first seam as
its sole representative. The supplied original occurrence reordering
transports its input; no equality scan or cancellation search runs.
-/
public def pairedRest {count : Nat} {boundary : List (OrientedEdge count)}
    (first : BoundarySplit boundary) (second : BoundarySplit first.rest)
    (opposite : second.edge = first.edge.reverse)
    (reduced : second.rest.Pairwise (fun left right => left ≠ right.reverse)) :
    EdgeCancellation boundary :=
  EdgeCancellation.reorderInput (EdgeCancellation.pairedBoundary second.rest [first.edge] reduced)
    (paired_input_ordering first second opposite)

/-- The declared one-pair cancellation retains the exact actual second cyclic remainder. -/
public theorem pairedRest_boundary {count : Nat} {boundary : List (OrientedEdge count)}
    (first : BoundarySplit boundary) (second : BoundarySplit first.rest)
    (opposite : second.edge = first.edge.reverse)
    (reduced : second.rest.Pairwise (fun left right => left ≠ right.reverse)) :
    (pairedRest first second opposite reduced).boundary = second.rest :=
  (EdgeCancellation.reorderInput_boundary
    (EdgeCancellation.pairedBoundary second.rest [first.edge] reduced)
    (paired_input_ordering first second opposite)).trans
    (EdgeCancellation.pairedBoundary_boundary second.rest [first.edge] reduced)

/-- The actual first selected occurrence is the same sole signed representative of the declared pair. -/
public theorem pairedRest_internalEdges {count : Nat} {boundary : List (OrientedEdge count)}
    (first : BoundarySplit boundary) (second : BoundarySplit first.rest)
    (opposite : second.edge = first.edge.reverse)
    (reduced : second.rest.Pairwise (fun left right => left ≠ right.reverse)) :
    (pairedRest first second opposite reduced).internalEdges = [first.edge] :=
  (EdgeCancellation.reorderInput_internalEdges
    (EdgeCancellation.pairedBoundary second.rest [first.edge] reduced)
    (paired_input_ordering first second opposite)).trans
    (EdgeCancellation.pairedBoundary_internalEdges second.rest [first.edge] reduced)

/-- Two actual nested boundary splits move precisely their two selected occurrences behind their same residual word.

No relation between the selected edges is required. Their actual cut
endpoints and signed occurrences remain separate throughout the original
finite reordering certificates.
-/
public theorem two_rests_occurrences {count : Nat} {boundary : List (OrientedEdge count)}
    (first : BoundarySplit boundary) (second : BoundarySplit first.rest) :
    EdgeReordering boundary (second.rest ++ [first.edge, second.edge]) := by
  have original := first.ordering.trans (EdgeReordering.cons first.edge second.ordering)
  have move := EdgeCancellation.EdgeReordering.append_swap [first.edge, second.edge] second.rest []
  have before : ([first.edge, second.edge] ++ second.rest) ++ [] =
      first.edge :: second.edge :: second.rest := Append.append_nil _
  have after : (second.rest ++ [first.edge, second.edge]) ++ [] =
      second.rest ++ [first.edge, second.edge] := Append.append_nil _
  exact original.trans (Eq.mp (congrArg₂ EdgeReordering before after) move)

end Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes.BoundarySplit
