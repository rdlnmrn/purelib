module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
public import Purelib.RootIsolation.Power.Grid.Edge
public import Purelib.Polynomial.Geometry.Grid.EdgeBank
import Purelib.Data.List.Membership
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace.Refinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Cached actual power-root transports on grid edges

Each positive edge retains its original line payload, complete finite
power-frame transport and materialized endpoint matching. Reverse queries
read the same stored path in the opposite direction and its inverse map.
Exact endpoint lookup never reconstructs an edge transport.
-/

public section

namespace Purelib.RootIsolation.Power.Grid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation
open Purelib.Riemann.Branches
open Frame.Preparation.Segment (Budget)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}

namespace EdgeBank

set_option genInjectivity false in
/-- One original grid edge with its cached finite transport and exact stored endpoint matching.

The original edge retains its line and endpoint witnesses. Its transport
uses the same original vertex bank, and the stored matching is exactly the
composition of those retained continuation and classification rows.
-/
structure Entry (frames : FrameBank grid degree) : Type 1 where
  /-- The exact original starting grid coordinate. -/
  start : Gaussian.Basic.Canonical
  /-- The exact original finishing grid coordinate. -/
  finish : Gaussian.Basic.Canonical
  /-- The same original grid edge and its retained clear-line payload. -/
  edge : Walks.Edge grid start finish
  /-- The materialized complete transport between the original cached endpoint frames. -/
  transport : FrameBank.EdgeTransport frames edge
  /-- The stored endpoint matching on the original sheet index type. -/
  matching : Fin.Bijection degree.value degree.value
  /-- The matching is exactly the same retained transport's endpoint map. -/
  matching_eq : matching = transport.matching

constructive_injectivity Entry

namespace Entry

variable {frames : FrameBank grid degree}

/-- Read the exact ordered endpoint key of a retained original edge entry. -/
@[expose] def key (entry : Entry frames) : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical :=
  (entry.start, entry.finish)

/-- Materialize one original positive grid-edge transport and cache its same complete endpoint matching. -/
@[expose] def ofEdge (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    {start finish : Gaussian.Basic.Canonical} (edge : Walks.Edge grid start finish) : Entry frames :=
  let transport := FrameBank.EdgeTransport.ofEdge frames atLeastTwo edge
  let matching := transport.matching
  ⟨start, finish, edge, transport, matching, rfl⟩

/-- Find the first stored entry at an exact endpoint key without repeating its transport or matching computation. -/
@[expose] def lookup (key : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) :
    (entries : List (Entry frames)) → key ∈ entries.map Entry.key → {entry : Entry frames // entry.key = key}
  | [], member => (List.not_mem_nil member).elim
  | head :: tail, member =>
      if equal : key = head.key then ⟨head, equal.symm⟩
      else lookup key tail (by
        rcases Membership.mem_cons.mp member with same | remaining
        · exact (equal same).elim
        · exact remaining)

/-- Equal exact endpoint keys select the same complete entry from the retained cache.

The two membership witnesses certify lookup in the same original entry
spine. Transporting the key identity preserves the original selected value.
-/
theorem lookup_congr {first last : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical} (same : first = last)
    (entries : List (Entry frames)) (firstMember : first ∈ entries.map Entry.key)
    (lastMember : last ∈ entries.map Entry.key) :
    (lookup first entries firstMember).val = (lookup last entries lastMember).val := by
  cases same
  rfl

/-- Exact endpoint lookup selects an actual member of the same stored entry spine. -/
theorem lookup_mem (key : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) :
    ∀ (entries : List (Entry frames)) (member : key ∈ entries.map Entry.key),
      (lookup key entries member).val ∈ entries
  | [], member => (List.not_mem_nil member).elim
  | head :: tail, member => by
      unfold lookup
      by_cases equal : key = head.key
      · rewrite [dite_eq_left equal]
        exact List.mem_cons_self
      · rewrite [dite_eq_right equal]
        exact List.mem_cons_of_mem head (lookup_mem key tail _)

end Entry

set_option genInjectivity false in
/-- A stored actual edge path with its orientation and exact requested endpoint identities.

Backward traversal retains the original forward path data and uses its
inverse endpoint map. Both orientations keep the same materialized tracks,
subedge movement certificates and original endpoint classifications.
-/
inductive Connection (frames : FrameBank grid degree) :
    Gaussian.Basic.Canonical → Gaussian.Basic.Canonical → Type 1
  /-- Traverse the same cached original edge path from its retained start to its retained finish. -/
  | forward {start finish} (entry : Entry frames) (endpoints : entry.key = (start, finish)) :
      Connection frames start finish
  /-- Traverse the same cached original edge path from its retained finish to its retained start. -/
  | backward {start finish} (entry : Entry frames) (endpoints : entry.key = (finish, start)) :
      Connection frames start finish

constructive_injectivity Connection

namespace Connection

variable {frames : FrameBank grid degree} {start finish : Gaussian.Basic.Canonical}

/-- Read the same original stored edge entry in either traversal direction. -/
@[expose] def entry : Connection frames start finish → Entry frames
  | .forward entry _ => entry
  | .backward entry _ => entry

/-- Read the original affine edge parameterization in its retained traversal direction. -/
@[expose] def pointAt (connection : Connection frames start finish) (parameter : Fraction.Rational) :
    Gaussian.Basic.Canonical :=
  match connection with
  | .forward entry _ => entry.edge.segment.pointAt parameter
  | .backward entry _ => entry.edge.segment.pointAt (1 - parameter)

/-- The oriented retained edge starts at its exact requested starting coordinate. -/
theorem pointAt_zero (connection : Connection frames start finish) : connection.pointAt 0 = start := by
  cases connection with
  | forward entry same =>
      change entry.edge.segment.pointAt 0 = start
      rewrite [entry.edge.segment.pointAt_zero]
      exact congrArg Prod.fst same
  | backward entry same =>
      change entry.edge.segment.pointAt (1 - 0) = start
      rewrite [show (1 : Fraction.Rational) - 0 = 1 by ring1, entry.edge.segment.pointAt_one]
      exact congrArg Prod.snd same

/-- The oriented retained edge finishes at its exact requested finishing coordinate. -/
theorem pointAt_one (connection : Connection frames start finish) : connection.pointAt 1 = finish := by
  cases connection with
  | forward entry same =>
      change entry.edge.segment.pointAt 1 = finish
      rewrite [entry.edge.segment.pointAt_one]
      exact congrArg Prod.snd same
  | backward entry same =>
      change entry.edge.segment.pointAt (1 - 1) = finish
      rewrite [show (1 : Fraction.Rational) - 1 = 0 by ring1, entry.edge.segment.pointAt_zero]
      exact congrArg Prod.fst same

/-- Reversing a unit-interval parameter retains both exact rational bounds. -/
private theorem reverseParameter_inside (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    0 ≤ 1 - parameter ∧ 1 - parameter ≤ 1 := by
  have upper := Fraction.Order.Arithmetic.sub_le_sub_left_direct inside.1 (1 : Fraction.Rational)
  rewrite [show (1 : Fraction.Rational) - 0 = 1 by ring1] at upper
  exact ⟨Fraction.Order.Arithmetic.sub_nonneg_direct inside.2, upper⟩

/-- Every oriented unit-interval sample stays in the same original grid ambient box. -/
theorem pointAt_contains (connection : Connection frames start finish) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) : ambient.Contains (connection.pointAt parameter) := by
  cases connection with
  | forward entry _ => exact entry.edge.segment.pointAt_contains entry.edge.withinAmbient parameter inside
  | backward entry _ =>
      exact entry.edge.segment.pointAt_contains entry.edge.withinAmbient (1 - parameter)
        (reverseParameter_inside parameter inside)

/-- Every oriented unit-interval sample retains the original polynomial's certified nonzero radicand. -/
theorem pointAt_eval_ne_zero (connection : Connection frames start finish) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) : polynomial.eval (connection.pointAt parameter) ≠ 0 := by
  cases connection with
  | forward entry _ => exact entry.edge.segment.pointAt_eval_ne_zero parameter inside
  | backward entry _ =>
      exact entry.edge.segment.pointAt_eval_ne_zero (1 - parameter) (reverseParameter_inside parameter inside)

/-- Read the cached forward endpoint matching or its inverse according to the actual path orientation. -/
@[expose] def matching : Connection frames start finish → Fin.Bijection degree.value degree.value
  | .forward entry _ => entry.matching
  | .backward entry _ => Fin.Bijection.reverse entry.matching

/-- Reverse traversal of the same stored actual path without reconstructing any continuation rows. -/
@[expose] def reverse : Connection frames start finish → Connection frames finish start
  | .forward entry same => .backward entry same
  | .backward entry same => .forward entry same

/-- Reversing the same stored actual path twice restores its complete original connection. -/
theorem reverse_reverse (connection : Connection frames start finish) : connection.reverse.reverse = connection := by
  cases connection <;> rfl

/-- Reversing a connection retains the complete original cached entry. -/
theorem reverse_entry (connection : Connection frames start finish) : connection.reverse.entry = connection.entry := by
  cases connection <;> rfl

/-- Opposite traversal reads the same original affine path with reversed parameter. -/
theorem pointAt_reverse (connection : Connection frames start finish) (parameter : Fraction.Rational) :
    connection.reverse.pointAt parameter = connection.pointAt (1 - parameter) := by
  cases connection with
  | forward entry _ => rfl
  | backward entry _ =>
      change entry.edge.segment.pointAt parameter = entry.edge.segment.pointAt (1 - (1 - parameter))
      exact congrArg entry.edge.segment.pointAt (by ring1)

/-- Reversing the same stored path reads the original endpoint map's inverse. -/
theorem reverse_forward (connection : Connection frames start finish) (index : Fin degree.value) :
    connection.reverse.matching.forward index = connection.matching.backward index := by
  cases connection <;> rfl

end Connection

end EdgeBank

/-- The shared positive grid-edge bank retaining actual power-root transport entries from its original frame bank. -/
abbrev EdgeBank (frames : FrameBank grid degree) :=
  Geometry.Grid.EdgeBank grid (EdgeBank.Entry frames) EdgeBank.Entry.key

namespace EdgeBank

variable {frames : FrameBank grid degree}

/-- Materialize all original positive grid-edge transports once through the shared exact-coverage constructor. -/
def ofFrames (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value) : EdgeBank frames :=
  Geometry.Grid.EdgeBank.build grid Entry.key (fun edge => Entry.ofEdge frames atLeastTwo edge) (fun _ => rfl)

/-- Every stored automatic edge transport retains its actual dyadic parameter word at its measured trace depth.

The property concerns the materialized entry selected by membership in the
original bank. Arbitrary supplied banks need no canonical subdivision
assumption; the automatic constructor certifies its own retained entries.
-/
theorem ofFrames_parameterEdges (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (entry : Entry frames) (member : entry ∈ (ofFrames frames atLeastTwo).entries) :
    (Frame.Preparation.Segment.Budget.Trace.parameterEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) =
      ClearSheetContinuation.Subdivision.dyadicEdges entry.transport.binaryDepth
        Budget.startParameter Budget.finishParameter :=
  Geometry.Grid.EdgeBank.build_property grid Entry.key
    (fun edge => Entry.ofEdge frames atLeastTwo edge) (fun _ => rfl)
    (fun entry => (Frame.Preparation.Segment.Budget.Trace.parameterEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) =
      ClearSheetContinuation.Subdivision.dyadicEdges entry.transport.binaryDepth
        Budget.startParameter Budget.finishParameter)
    (fun edge => FrameBank.EdgeTransport.ofEdge_parameterEdges frames atLeastTwo edge) entry member

/-- Read an actual cached connection in either orientation using only exact ordered endpoint lookup. -/
@[expose] def edge (bank : EdgeBank frames) : {start finish : Gaussian.Basic.Canonical} →
    Walks.Edge grid start finish → Connection frames start finish
  | _, _, .horizontal interval adjacent line member =>
      let retained := Entry.lookup _ bank.entries (bank.horizontal interval adjacent line member)
      .forward retained.val retained.property
  | _, _, .vertical interval adjacent line member =>
      let retained := Entry.lookup _ bank.entries (bank.vertical interval adjacent line member)
      .forward retained.val retained.property
  | _, _, .reverse original => (bank.edge original).reverse

/-- Every oriented edge query retains an actual entry from the same original bank, including reverse queries. -/
theorem edge_entry_mem (bank : EdgeBank frames) : {start finish : Gaussian.Basic.Canonical} →
    (edge : Walks.Edge grid start finish) → (bank.edge edge).entry ∈ bank.entries
  | _, _, .horizontal interval adjacent line member =>
      Entry.lookup_mem _ bank.entries (bank.horizontal interval adjacent line member)
  | _, _, .vertical interval adjacent line member =>
      Entry.lookup_mem _ bank.entries (bank.vertical interval adjacent line member)
  | _, _, .reverse original => by
      have retained := edge_entry_mem bank original
      change (bank.edge original).reverse.entry ∈ bank.entries
      cases connection : bank.edge original with
      | forward entry same =>
          rewrite [connection] at retained
          exact retained
      | backward entry same =>
          rewrite [connection] at retained
          exact retained

/-- The actual cached entry selected in either orientation keeps the automatic bank's measured dyadic word. -/
theorem edge_parameterEdges (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    {start finish : Gaussian.Basic.Canonical} (edge : Walks.Edge grid start finish) :
    (Frame.Preparation.Segment.Budget.Trace.parameterEdges
      (segment := ((ofFrames frames atLeastTwo).edge edge).entry.edge.segment)
      ((ofFrames frames atLeastTwo).edge edge).entry.transport.transport.trace) =
      ClearSheetContinuation.Subdivision.dyadicEdges
        ((ofFrames frames atLeastTwo).edge edge).entry.transport.binaryDepth
        Budget.startParameter Budget.finishParameter :=
  ofFrames_parameterEdges frames atLeastTwo _ ((ofFrames frames atLeastTwo).edge_entry_mem edge)

/-- Geometric refinement of the selected cached entry is its complete dyadic word at its retained depth plus extra. -/
theorem edge_refinedEdges (frames : FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    {start finish : Gaussian.Basic.Canonical} (edge : Walks.Edge grid start finish) (extra : Nat) :
    (Frame.Preparation.Segment.Budget.Trace.refinedEdges
      (segment := ((ofFrames frames atLeastTwo).edge edge).entry.edge.segment)
      ((ofFrames frames atLeastTwo).edge edge).entry.transport.transport.trace) extra =
      ((ofFrames frames atLeastTwo).edge edge).entry.edge.segment.dyadicEdges
        (((ofFrames frames atLeastTwo).edge edge).entry.transport.binaryDepth + extra)
        Budget.startParameter Budget.finishParameter :=
  Frame.Preparation.Segment.Budget.Trace.refinedEdges_eq
    (segment := ((ofFrames frames atLeastTwo).edge edge).entry.edge.segment) _ _ extra Budget.finishParameter
    (edge_parameterEdges frames atLeastTwo edge)

/-- A reverse query reads the same cached edge entry and its original inverse endpoint map. -/
theorem edge_reverse_forward (bank : EdgeBank frames) {start finish : Gaussian.Basic.Canonical}
    (edge : Walks.Edge grid start finish) (index : Fin degree.value) :
    (bank.edge (.reverse edge)).matching.forward index = (bank.edge edge).matching.backward index :=
  Connection.reverse_forward _ index

/-- Compose a retained original grid walk's cached matchings in its actual traversal order. -/
@[expose] def along (bank : EdgeBank frames) : {start finish : Gaussian.Basic.Canonical} →
    Walks.Walk grid start finish → Fin.Bijection degree.value degree.value
  | _, _, .nil _ => Fin.Bijection.identity degree.value
  | _, _, .cons edge remaining => Fin.Bijection.comp (bank.along remaining) (bank.edge edge).matching

end EdgeBank

end Purelib.RootIsolation.Power.Grid
