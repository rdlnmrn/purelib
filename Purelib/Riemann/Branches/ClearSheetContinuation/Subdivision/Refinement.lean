module

import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Dyadic
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
import Purelib.Data.List.Append
public import Purelib.Data.List.Flatten.Occurrence
public import Purelib.Data.Vector.Dependent
public import Purelib.Integration.Partition.Interval.Chain.Indexed
import Purelib.Data.List.Flatten
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.GetD
import Purelib.Data.List.Prefix.Take
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Original dyadic refinement occurrences and endpoint chains

The original dyadic addition law identifies the complete refined edge word
with the ordered flattening of its coarse fibers. The existing Flatten
occurrence locator retains both original bounded indices and the full prefix
offset. All readbacks consume that actual result without locating again.
-/

public section

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib
open Purelib.Algebra
open Purelib.Data.Rat.Fraction
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Partition (Interval)

/-- A sum of dyadic depths refines every original coarse edge into its exact ordered target block.

Both halves at each original midpoint retain their order and endpoint
records. No strictness, distinctness or numerical owner is required.
-/
theorem dyadicTargets_refine (earlier additional : Nat) (left right : Endpoint) :
    dyadicTargets (earlier + additional) left right =
      (dyadicEdges earlier left right).flatMap (fun edge => dyadicTargets additional edge.left edge.right) := by
  induction earlier generalizing left right with
  | zero =>
      rewrite [Nat.zero_add]
      change dyadicTargets additional left right = dyadicTargets additional left right ++ []
      exact (Append.append_nil _).symm
  | succ earlier inductionHypothesis =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      rewrite [Nat.succ_add]
      change dyadicTargets (earlier + additional) left middle ++
          dyadicTargets (earlier + additional) middle right =
        (dyadicEdges earlier left middle ++ dyadicEdges earlier middle right).flatMap
          (fun edge => dyadicTargets additional edge.left edge.right)
      rewrite [Flatten.flatMap_append]
      exact congrArg₂ List.append (inductionHypothesis left middle) (inductionHypothesis middle right)

/-- Refining the original consecutive target word preserves its whole original final Endpoint record.

Every block ends at its same original target. Structural concatenation
therefore keeps the final occurrence even when endpoint values repeat.
-/
theorem refinedTargets_finalTarget (additional : Nat) (left : Endpoint) (targets : List Endpoint) :
    finalTarget left ((parameterEdgesFrom left targets).flatMap
      (fun edge => dyadicTargets additional edge.left edge.right)) = finalTarget left targets := by
  induction targets generalizing left with
  | nil => rfl
  | cons next remaining inductionHypothesis =>
      change finalTarget left (dyadicTargets additional left next ++
        (parameterEdgesFrom next remaining).flatMap
          (fun edge => dyadicTargets additional edge.left edge.right)) = finalTarget next remaining
      rewrite [finalTarget_append, dyadicTargets_finalTarget]
      exact inductionHypothesis next

/-- Refinement multiplies the actual target occurrence count by the exact binary block size.

Every original consecutive edge contributes its complete original dyadic
target list, including stationary or repeated occurrences.
-/
theorem refinedTargets_length (additional : Nat) (left : Endpoint) (targets : List Endpoint) :
    ((parameterEdgesFrom left targets).flatMap
      (fun edge => dyadicTargets additional edge.left edge.right)).length = targets.length * 2 ^ additional := by
  induction targets generalizing left with
  | nil => exact (Nat.zero_mul _).symm
  | cons next remaining inductionHypothesis =>
      change (dyadicTargets additional left next ++
        (parameterEdgesFrom next remaining).flatMap
          (fun edge => dyadicTargets additional edge.left edge.right)).length =
        (remaining.length + 1) * 2 ^ additional
      rewrite [Append.length_append, dyadicTargets_length, inductionHypothesis]
      exact (Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm

namespace ParameterEdge

/-- Read the original dyadic edge's two exact scalar endpoints as an interval. -/
@[expose] def interval (edge : ParameterEdge) : Interval :=
  ⟨edge.left.parameter, edge.right.parameter⟩

end ParameterEdge

/-- The actual ordered dyadic interval word chains its original endpoints exactly. -/
theorem dyadicEdges_chain (depth : Nat) (left right : Endpoint) :
    Interval.Chain left.parameter right.parameter ((dyadicEdges depth left right).map ParameterEdge.interval) := by
  induction depth generalizing left right with
  | zero => exact .cons (.nil right.parameter)
  | succ depth retained =>
      let middle : Endpoint := ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      change Interval.Chain left.parameter right.parameter
        ((dyadicEdges depth left middle ++ dyadicEdges depth middle right).map ParameterEdge.interval)
      rewrite [Map.map_append]
      exact Interval.Chain.append (retained left middle) (retained middle right)

/-- Every original indexed dyadic width is nonnegative on its SAME ordered original interval. -/
theorem dyadicEdges_width_nonnegative (depth : Nat) (left right : Endpoint)
    (ordered : left.parameter ≤ right.parameter) (index : Fin (dyadicEdges depth left right).length) :
    0 ≤ ((dyadicEdges depth left right)[index.val]'index.isLt).right.parameter -
      ((dyadicEdges depth left right)[index.val]'index.isLt).left.parameter :=
  Order.Arithmetic.sub_nonneg_direct (dyadicEdges_bounds depth left right ordered _
    (List.getElem_mem index.isLt)).2.1

/-- The SAME original indexed dyadic widths sum to the original outer interval width, with no count multiplier. -/
theorem dyadicEdges_sum_widths (depth : Nat) (left right : Endpoint) :
    FiniteSum.Fin.sumFin (fun index : Fin (dyadicEdges depth left right).length =>
      ((dyadicEdges depth left right)[index.val]'index.isLt).right.parameter -
        ((dyadicEdges depth left right)[index.val]'index.isLt).left.parameter) =
          right.parameter - left.parameter := by
  let intervals := fun index : Fin (dyadicEdges depth left right).length =>
    ParameterEdge.interval ((dyadicEdges depth left right)[index.val]'index.isLt)
  have table : List.ofFn intervals = (dyadicEdges depth left right).map ParameterEdge.interval :=
    OfFn.Basic.ofFn_map_cast (dyadicEdges depth left right) rfl ParameterEdge.interval
  have chain := Eq.mpr (congrArg (Interval.Chain left.parameter right.parameter) table)
    (dyadicEdges_chain depth left right)
  exact Interval.Chain.sum_widths intervals chain

/-- The original ordered fibers refine each original coarse edge at the retained additional depth. -/
@[expose] def refinementBlocks (coarse additional : Nat) (left right : Endpoint) : List (List ParameterEdge) :=
  (dyadicEdges coarse left right).map (fun edge => dyadicEdges additional edge.left edge.right)

/-- Their exact ordered flattening is the original dyadic subdivision at the sum of depths. -/
theorem refinementBlocks_eq (coarse additional : Nat) (left right : Endpoint) :
    dyadicEdges (coarse + additional) left right = (refinementBlocks coarse additional left right).flatten :=
  (dyadicEdges_add coarse additional left right).trans (Flatten.flatMap_eq _ _)

/-- The ordered fine target word is the flattening of the SAME coarse edges' original dyadic target words.

Each coarse occurrence keeps its own complete endpoints and its original
ordered target block. Repeated endpoints are retained as occurrences;
this identity neither locates a root by coordinates nor creates a root
Owner, path, request or observation.
-/
theorem refinementTargets_eq (coarse additional : Nat) (left right : Endpoint) :
    dyadicTargets (coarse + additional) left right =
      ((dyadicEdges coarse left right).map
        (fun edge => dyadicTargets additional edge.left edge.right)).flatten := by
  induction coarse generalizing left right with
  | zero =>
      rewrite [Nat.zero_add]
      change dyadicTargets additional left right = dyadicTargets additional left right ++ []
      exact (Append.append_nil _).symm
  | succ coarse previous =>
      let middle : Endpoint :=
        ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
      rewrite [Nat.succ_add]
      change dyadicTargets (coarse + additional) left middle ++
          dyadicTargets (coarse + additional) middle right =
        ((dyadicEdges coarse left middle ++ dyadicEdges coarse middle right).map
          (fun edge => dyadicTargets additional edge.left edge.right)).flatten
      rewrite [Map.map_append, Flatten.flatten_append]
      exact congrArg₂ List.append (previous left middle) (previous middle right)

/-- Both orders of coarse/additional depth have the SAME complete original refined word. -/
theorem refinementBlocks_comm (first last : Nat) (left right : Endpoint) :
    (refinementBlocks first last left right).flatten = (refinementBlocks last first left right).flatten :=
  (refinementBlocks_eq first last left right).symm.trans
    ((congrArg (fun depth => dyadicEdges depth left right) (Nat.add_comm first last)).trans
      (refinementBlocks_eq last first left right))

/-- Insert the bounded child of one original edge at its exact ordinal in the complete refined word.

The original row and child determine the index through their uniform
dyadic block width. The entire child edge keeps its original endpoints.
-/
def refinedEdgeIndex (coarse additional : Nat) (left right : Endpoint)
    (row : Fin (dyadicEdges coarse left right).length)
    (child : Fin (dyadicEdges additional ((dyadicEdges coarse left right).get row).left
      ((dyadicEdges coarse left right).get row).right).length) :
    Fin (dyadicEdges (coarse + additional) left right).length :=
  let edges := dyadicEdges coarse left right
  let fiber := fun edge : ParameterEdge => dyadicEdges additional edge.left edge.right
  let width := 2 ^ additional
  let column : Fin width := Fin.cast (dyadicEdges_length additional (edges.get row).left (edges.get row).right) child
  let offset := Flatten.flatMap_index_lt edges fiber width
    (fun edge _ => dyadicEdges_length additional edge.left edge.right) row column
  Fin.cast (congrArg List.length (dyadicEdges_add coarse additional left right)).symm
    (Fin.mk (row.val * width + column.val) offset)

/-- The whole child edge at its global refinement ordinal has both original local endpoints. -/
theorem refinedEdge_eq (coarse additional : Nat) (left right : Endpoint)
    (row : Fin (dyadicEdges coarse left right).length)
    (child : Fin (dyadicEdges additional ((dyadicEdges coarse left right).get row).left
      ((dyadicEdges coarse left right).get row).right).length) :
    (dyadicEdges (coarse + additional) left right).get (refinedEdgeIndex coarse additional left right row child) =
      (dyadicEdges additional ((dyadicEdges coarse left right).get row).left
        ((dyadicEdges coarse left right).get row).right).get child := by
  let edges := dyadicEdges coarse left right
  let fiber := fun edge : ParameterEdge => dyadicEdges additional edge.left edge.right
  let width := 2 ^ additional
  let lengths : ∀ edge ∈ edges, (fiber edge).length = width :=
    fun edge _ => dyadicEdges_length additional edge.left edge.right
  let column : Fin width := Fin.cast (lengths (edges.get row) (List.get_mem _ _)) child
  let offset := Flatten.flatMap_index_lt edges fiber width lengths row column
  let index : Fin (edges.flatMap fiber).length := ⟨row.val * width + column.val, offset⟩
  have joined := Data.List.at_cast (dyadicEdges_add coarse additional left right).symm index
  have rowRead := Flatten.getElem_flatMap_uniform edges fiber width lengths
    row.val row.isLt column.val column.isLt offset
  exact joined.trans rowRead

/-- Locate one actual refined occurrence in its exact original coarse fiber and retain the full prefix identity.

Only the original ordered dyadic addition equality casts the input index.
The existing Flatten.locate operation executes once. Its result retains
both bounded original occurrences and is consumed directly by the following
readbacks; equal endpoint labels never select an occurrence.
-/
def refinementOccurrence (coarse additional : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (coarse + additional) left right).length) :
    Flatten.Occurrence (refinementBlocks coarse additional left right)
      (Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)) index) :=
  Flatten.locate (refinementBlocks coarse additional left right)
    (Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)) index)

namespace refinementOccurrence

variable {coarse additional : Nat} {left right : Endpoint}
    {index : Fin (dyadicEdges (coarse + additional) left right).length}
    (found : Flatten.Occurrence (refinementBlocks coarse additional left right)
      (Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)) index))

/-- Read the SAME retained coarse occurrence, transporting only the mapped-list length index. -/
@[expose] def coarseIndex : Fin (dyadicEdges coarse left right).length :=
  Fin.cast (Map.length_map _ _) found.1

/-- Read the SAME selected original coarse edge from its retained bounded occurrence. -/
@[expose] def coarseEdge : ParameterEdge :=
  (dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt

/-- The SAME retained fiber is the original dyadic refinement of the selected coarse edge. -/
theorem block_eq :
    (refinementBlocks coarse additional left right)[found.1.val]'found.1.isLt =
      dyadicEdges additional
        ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).left
        ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).right :=
  Map.getElem_map _ _ found.1.val (coarseIndex found).isLt found.1.isLt

/-- Read the SAME retained inner occurrence at its original selected coarse fiber. -/
@[expose] def localIndex : Fin (dyadicEdges additional
    ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).left
    ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).right).length :=
  Fin.cast (congrArg List.length (block_eq found)) found.2.val

/-- The actual refined edge is that SAME bounded inner edge of the retained original coarse occurrence. -/
theorem edge_eq : (dyadicEdges (coarse + additional) left right)[index.val]'index.isLt =
    (dyadicEdges additional
      ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).left
      ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).right)[
        (localIndex found).val]'(localIndex found).isLt := by
  have original := Data.List.at_cast (refinementBlocks_eq coarse additional left right) index
  have inner := Data.List.at_cast (block_eq found) found.2.val
  exact original.symm.trans (found.2.property.1.trans inner.symm)

/-- The exact prefix before the selected original coarse occurrence has its original fixed dyadic fiber length. -/
theorem prefix_length :
    ((refinementBlocks coarse additional left right).take found.1.val).flatten.length =
      (coarseIndex found).val * 2 ^ additional := by
  let edges := dyadicEdges coarse left right
  let fiber := fun edge : ParameterEdge => dyadicEdges additional edge.left edge.right
  have prefix_eq : (refinementBlocks coarse additional left right).take found.1.val =
      (edges.take (coarseIndex found).val).map fiber :=
    (Map.map_take fiber edges (coarseIndex found).val).symm
  have size : (edges.take (coarseIndex found).val).length = (coarseIndex found).val :=
    Prefix.Take.length_take_of_le (coarseIndex found).isLt.le
  calc
    _ = ((edges.take (coarseIndex found).val).map fiber).flatten.length := congrArg (fun entries =>
      entries.flatten.length) prefix_eq
    _ = ((edges.take (coarseIndex found).val).flatMap fiber).length :=
      (congrArg List.length (Flatten.flatMap_eq _ _)).symm
    _ = (edges.take (coarseIndex found).val).length * 2 ^ additional :=
      Flatten.flatMap_length_of_constant _ fiber (2 ^ additional)
        (fun edge _member => dyadicEdges_length additional edge.left edge.right)
    _ = _ := congrArg (fun length => length * 2 ^ additional) size

/-- The original refined edge retains its full coarse-prefix offset and same inner natural coordinate. -/
theorem offset : index.val =
    ((refinementBlocks coarse additional left right).take found.1.val).flatten.length + (localIndex found).val :=
  found.2.property.2

/-- The retained refined edge lies inside its SAME original coarse interval with its original orientation. -/
theorem bounds (ordered : left.parameter ≤ right.parameter) :
    ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).left.parameter ≤
        ((dyadicEdges (coarse + additional) left right)[index.val]'index.isLt).left.parameter ∧
      ((dyadicEdges (coarse + additional) left right)[index.val]'index.isLt).left.parameter ≤
        ((dyadicEdges (coarse + additional) left right)[index.val]'index.isLt).right.parameter ∧
      ((dyadicEdges (coarse + additional) left right)[index.val]'index.isLt).right.parameter ≤
        ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).right.parameter := by
  have coarseBounds := dyadicEdges_bounds coarse left right ordered _ (List.getElem_mem (coarseIndex found).isLt)
  have retained := dyadicEdges_bounds additional _ _ coarseBounds.2.1 _ (List.getElem_mem (localIndex found).isLt)
  exact Eq.mpr (congrArg (fun edge : ParameterEdge =>
    ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).left.parameter ≤
      edge.left.parameter ∧ edge.left.parameter ≤ edge.right.parameter ∧ edge.right.parameter ≤
        ((dyadicEdges coarse left right)[(coarseIndex found).val]'(coarseIndex found).isLt).right.parameter)
      (edge_eq found)) retained

/-- Two original dyadic occurrence outcomes at the SAME flattened index retain exactly the SAME coarse/local indices.

All dyadic fibers have the original length 2^additional. Their full prefix
offsets give the same row-major natural code. Existing finite-pair code
injectivity identifies the two bounded indices independently of their edge
values, so repeated parameter labels do not select or merge occurrences.
-/
theorem unique
    (last : Flatten.Occurrence (refinementBlocks coarse additional left right)
      (Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)) index)) : found = last := by
  let encode := fun retained : Flatten.Occurrence (refinementBlocks coarse additional left right)
      (Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)) index) =>
    (coarseIndex retained,
      Fin.cast (dyadicEdges_length additional (coarseEdge retained).left (coarseEdge retained).right)
        (localIndex retained))
  have firstCode : index.val = (encode found).1.val * 2 ^ additional + (encode found).2.val :=
    (offset found).trans (congrArg (fun length => length + (localIndex found).val) (prefix_length found))
  have lastCode : index.val = (encode last).1.val * 2 ^ additional + (encode last).2.val :=
    (offset last).trans (congrArg (fun length => length + (localIndex last).val) (prefix_length last))
  have same := Data.Fin.Product.Code.pairCode_injective (firstCode.symm.trans lastCode)
  have outer : found.1 = last.1 := Fin.ext (congrArg (fun pair => pair.1.val) same)
  have inner : found.2.val.val = last.2.val.val := congrArg (fun pair => pair.2.val) same
  cases found with
  | mk firstOuter firstInner =>
      cases last with
      | mk lastOuter lastInner =>
          cases outer
          exact congrArg (Sigma.mk firstOuter) (Subtype.ext (Fin.ext inner))

/-- Place an original coarse/local occurrence at its exact fine index and retain the complete occurrence.

This is the original finite block placement, including its value and
prefix-offset certificates. The returned index and occurrence share the
same single `Flatten.position` result; no locator or geometric reading
is executed again.
-/
@[expose] def place (coarse additional : Nat) (left right : Endpoint)
    (outer : Fin (dyadicEdges coarse left right).length)
    (inner : Fin (dyadicEdges additional
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).left
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).right).length) :
    (index : Fin (dyadicEdges (coarse + additional) left right).length) ×
      Flatten.Occurrence (refinementBlocks coarse additional left right)
        (Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)) index) :=
  let edges := dyadicEdges coarse left right
  let tableOuter : Fin (refinementBlocks coarse additional left right).length := Fin.cast
    (Map.length_map (fun edge : ParameterEdge => dyadicEdges additional edge.left edge.right) edges).symm outer
  have blockEq : (refinementBlocks coarse additional left right)[tableOuter.val]'tableOuter.isLt =
      dyadicEdges additional (edges[outer.val]'outer.isLt).left (edges[outer.val]'outer.isLt).right :=
    Map.getElem_map _ _ outer.val outer.isLt tableOuter.isLt
  let tableInner := Fin.cast (congrArg List.length blockEq).symm inner
  let selected := Flatten.position (refinementBlocks coarse additional left right) tableOuter tableInner
  let index := Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)).symm
    selected.val
  let expected : Flatten.Occurrence (refinementBlocks coarse additional left right)
      (Fin.cast (congrArg List.length (refinementBlocks_eq coarse additional left right)) index) :=
    ⟨tableOuter, ⟨tableInner, selected.property⟩⟩
  ⟨index, expected⟩

/-- The placed occurrence keeps the same original bounded coarse index. -/
theorem place_coarse (coarse additional : Nat) (left right : Endpoint)
    (outer : Fin (dyadicEdges coarse left right).length)
    (inner : Fin (dyadicEdges additional
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).left
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).right).length) :
    coarseIndex (place coarse additional left right outer inner).2 = outer := by
  apply Fin.ext
  rfl

/-- The placed occurrence retains its original local natural coordinate, including repeated edge values. -/
theorem place_local_val (coarse additional : Nat) (left right : Endpoint)
    (outer : Fin (dyadicEdges coarse left right).length)
    (inner : Fin (dyadicEdges additional
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).left
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).right).length) :
    (localIndex (place coarse additional left right outer inner).2).val = inner.val := (rfl)

/-- Original occurrence uniqueness gives the whole canonical locator factory for the same placed index.

The locator appears only in this equality proof. The placement operation
retains its original finite-index computation and performs no lookup.
-/
theorem place_factory (coarse additional : Nat) (left right : Endpoint)
    (outer : Fin (dyadicEdges coarse left right).length)
    (inner : Fin (dyadicEdges additional
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).left
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).right).length) :
    (place coarse additional left right outer inner).2 =
      refinementOccurrence coarse additional left right (place coarse additional left right outer inner).1 :=
  unique (coarse := coarse) (additional := additional) (left := left) (right := right)
    (index := (place coarse additional left right outer inner).1)
    (place coarse additional left right outer inner).2
    (refinementOccurrence coarse additional left right (place coarse additional left right outer inner).1)

/-- The same placed index retains its exact original row-major prefix code. -/
theorem place_val (coarse additional : Nat) (left right : Endpoint)
    (outer : Fin (dyadicEdges coarse left right).length)
    (inner : Fin (dyadicEdges additional
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).left
      ((dyadicEdges coarse left right)[outer.val]'outer.isLt).right).length) :
    (place coarse additional left right outer inner).1.val = outer.val * 2 ^ additional + inner.val := by
  let made := place coarse additional left right outer inner
  have code := (offset (coarse := coarse) (additional := additional) (left := left) (right := right)
    (index := made.1) made.2).trans
      (congrArg (fun size => size + (localIndex made.2).val)
        (prefix_length (coarse := coarse) (additional := additional) (left := left) (right := right)
          (index := made.1) made.2))
  have coordinates := congrArg₂
    (fun (source : Fin (dyadicEdges coarse left right).length) (localPosition : Nat) =>
      source.val * 2 ^ additional + localPosition)
    (place_coarse coarse additional left right outer inner)
    (place_local_val coarse additional left right outer inner)
  exact code.trans coordinates

end refinementOccurrence

/-- Decode the parent ordinal of the same original uniformly refined edge.

The second-coordinate size is the original dyadic block width. The
index remains an ordinal in the exact retained coarse edge word.
-/
def refinedParentIndex (coarse additional : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (coarse + additional) left right).length) :
    Fin (dyadicEdges coarse left right).length :=
  let count := 2 ^ additional
  let lengthRead : (dyadicEdges (coarse + additional) left right).length =
      count * (dyadicEdges coarse left right).length :=
    (dyadicEdges_length _ _ _).trans
      ((Nat.pow_add 2 coarse additional).trans
        ((Nat.mul_comm (2 ^ coarse) count).trans (congrArg (count * ·) (dyadicEdges_length _ _ _).symm)))
  Data.Fin.Product.Code.first (Nat.pow_pos (by decide : 0 < 2)) (Fin.cast lengthRead index)

/-- The arithmetic parent decoder selects the original retained occurrence's same coarse ordinal. -/
theorem refinedParentIndex_eq (coarse additional : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (coarse + additional) left right).length) :
    refinedParentIndex coarse additional left right index =
      refinementOccurrence.coarseIndex (refinementOccurrence coarse additional left right index) := by
  let actual := refinementOccurrence coarse additional left right index
  let parent := refinementOccurrence.coarseIndex actual
  let slot := refinementOccurrence.localIndex actual
  let coarseEdge := refinementOccurrence.coarseEdge actual
  let width := 2 ^ additional
  let column : Fin width := Fin.cast (dyadicEdges_length additional coarseEdge.left coarseEdge.right) slot
  have offset : index.val = parent.val * width + column.val :=
    (refinementOccurrence.offset actual).trans
      (congrArg (fun length => length + slot.val) (refinementOccurrence.prefix_length actual))
  apply Fin.ext
  change index.val / width = parent.val
  exact (congrArg (· / width) offset).trans (Data.Fin.Product.Code.div_code parent.val column)

/-- Both endpoints of the original adjacent child stay in the same decoded parent edge. -/
theorem refinedParentIndex_bounds (coarse additional : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (coarse + additional) left right).length)
    (ordered : left.parameter ≤ right.parameter) :
    let parent := (dyadicEdges coarse left right).get (refinedParentIndex coarse additional left right index)
    let child := (dyadicEdges (coarse + additional) left right).get index
    parent.left.parameter ≤ child.left.parameter ∧ child.left.parameter ≤ child.right.parameter ∧
      child.right.parameter ≤ parent.right.parameter := by
  let child := (dyadicEdges (coarse + additional) left right).get index
  let within (position : Fin (dyadicEdges coarse left right).length) : Prop :=
    let parent := (dyadicEdges coarse left right).get position
    parent.left.parameter ≤ child.left.parameter ∧ child.left.parameter ≤ child.right.parameter ∧
      child.right.parameter ≤ parent.right.parameter
  have same := congrArg within (refinedParentIndex_eq coarse additional left right index)
  exact same.mpr (refinementOccurrence.bounds (refinementOccurrence coarse additional left right index) ordered)

/-- Transport an original refined occurrence through the SAME complete dyadic word at the commuted depth sum. -/
@[expose] def commutedIndex (first last : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (first + last) left right).length) :
    Fin (dyadicEdges (last + first) left right).length :=
  Fin.cast (congrArg (fun depth => (dyadicEdges depth left right).length) (Nat.add_comm first last)) index

/-- Commuting the total depth preserves that SAME original refined edge occurrence. -/
theorem commutedIndex_edge (first last : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (first + last) left right).length) :
    (dyadicEdges (last + first) left right)[(commutedIndex first last left right index).val]'
      (commutedIndex first last left right index).isLt =
        (dyadicEdges (first + last) left right)[index.val]'index.isLt :=
  Data.List.at_cast (congrArg (fun depth => dyadicEdges depth left right) (Nat.add_comm first last)) index

/-- Both original coarse/fine occurrence outcomes at the SAME exact common refined edge.

This is the original product of two Flatten.Occurrence results, with both
bounded source indices retained. It adds no geometric or root hypothesis.
-/
@[expose] def RefinementPair (first last : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (first + last) left right).length) :=
  Flatten.Occurrence (refinementBlocks first last left right)
      (Fin.cast (congrArg List.length (refinementBlocks_eq first last left right)) index) ×
    Flatten.Occurrence (refinementBlocks last first left right)
      (Fin.cast (congrArg List.length (refinementBlocks_eq last first left right))
        (commutedIndex first last left right index))

/-- Materialize both original occurrence lookups once, preserving complete outcomes and exact common-edge indices. -/
def refinementPair (first last : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (first + last) left right).length) : RefinementPair first last left right index :=
  ⟨refinementOccurrence first last left right index,
    refinementOccurrence last first left right (commutedIndex first last left right index)⟩

/-- Materialize the two original occurrence outcomes once at every SAME common-fine coordinate. -/
def refinementPairs (first last : Nat) (left right : Endpoint) :
    Data.Vector.DependentVector (fun index => RefinementPair first last left right index) :=
  Data.Vector.DependentVector.ofFn (fun index => refinementPair first last left right index)

/-- The actual stored pair at every common-fine coordinate retains both complete original lookup factories. -/
theorem refinementPairs_get (first last : Nat) (left right : Endpoint)
    (index : Fin (dyadicEdges (first + last) left right).length) :
    (refinementPairs first last left right).get index = refinementPair first last left right index :=
  Data.Vector.DependentVector.ofFn_get _ index

/-- The actual target and edge refinement blocks have equal prefix lengths at every retained occurrence.

The proof follows the given edge word and finite prefix count. Each block
uses its original dyadic length law, without selecting an endpoint by its
coordinate or changing any bounded occurrence or root object.
-/
theorem refinement_prefix_length (depth : Nat) : (edges : List ParameterEdge) → (prefixCount : Nat) →
    (((edges.map (fun edge => dyadicTargets depth edge.left edge.right)).take prefixCount).flatten).length =
      (((edges.map (fun edge => dyadicEdges depth edge.left edge.right)).take prefixCount).flatten).length
  | [], prefixCount => by cases prefixCount <;> rfl
  | _ :: _, 0 => rfl
  | edge :: rest, prefixCount + 1 => by
      change (dyadicTargets depth edge.left edge.right ++
          ((rest.map (fun next => dyadicTargets depth next.left next.right)).take prefixCount).flatten).length =
        (dyadicEdges depth edge.left edge.right ++
          ((rest.map (fun next => dyadicEdges depth next.left next.right)).take prefixCount).flatten).length
      rewrite [Append.length_append, Append.length_append]
      exact congrArg₂ Nat.add
        ((dyadicTargets_length depth edge.left edge.right).trans (dyadicEdges_length depth edge.left edge.right).symm)
        (refinement_prefix_length depth rest prefixCount)

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

end
