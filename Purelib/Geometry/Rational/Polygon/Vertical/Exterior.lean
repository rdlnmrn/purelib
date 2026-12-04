module

public import Purelib.Geometry.Rational.Polygon.Vertical.Separation
public import Purelib.Data.List.Permutation
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Chain
import Purelib.Data.List.Filter
import Purelib.Data.List.GetD
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Original loop clocks and the generated polygon's actual exterior -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Polygon

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- Evaluate one original directed straight edge on its normalized parameter. -/
@[expose] def Edge.point (edge : Edge) (time : Rational) : Canonical :=
  PreparedSegmentCuts.point ⟨edge.start.x, edge.start.y⟩ ⟨edge.finish.x, edge.finish.y⟩ time

set_option genInjectivity false in
/-- One original directed edge and a proper subinterval of its original clock. -/
structure SourceSegment where
  /-- The actual original component, directed occurrence and endpoints. -/
  edge : Edge
  /-- The retained interval in the original edge's positive clock. -/
  clock : Interval
  /-- The first retained parameter is in the original unit interval. -/
  nonnegative : 0 ≤ clock.lower
  /-- The last retained parameter is in the original unit interval. -/
  atMostOne : clock.upper ≤ 1

constructive_injectivity SourceSegment

/-- The directed endpoint pair of one exact source subsegment. -/
@[expose] def SourceSegment.endpoints (segment : SourceSegment) : Canonical × Canonical :=
  (segment.edge.point segment.clock.lower, segment.edge.point segment.clock.upper)

/-- Read the same retained directed subsegment on its own normalized clock. -/
@[expose] def SourceSegment.point (segment : SourceSegment) (time : Rational) : Canonical :=
  PreparedSegmentCuts.point segment.endpoints.1 segment.endpoints.2 time

/-- The retained normalized clock agrees with the original affine source edge at every time. -/
theorem SourceSegment.affine_clock (segment : SourceSegment) (time : Rational) :
    segment.edge.point (segment.clock.lower + time * (segment.clock.upper - segment.clock.lower)) =
      segment.point time :=
  PreparedSegmentCuts.point_affine _ _ _ _ _

/-- Read the directed affine displacement of the original retained clock piece. -/
@[expose] def SourceSegment.ray (segment : SourceSegment) : Point Rational :=
  displacement (Chain.point segment.endpoints.1) (Chain.point segment.endpoints.2)

/-- Two clock pieces of one original directed edge contribute collinear rays, regardless of cut positions. -/
theorem SourceSegment.ray_collinear (first last : SourceSegment) (same : first.edge = last.edge) :
    positionDeterminant first.ray last.ray = 0 := by
  unfold SourceSegment.ray SourceSegment.endpoints
  rw [same]
  simp only [Edge.point, PreparedSegmentCuts.point, Chain.point, displacement, positionDeterminant]
  ring1

/-- Partition an original edge clock at the relevant polygon event coordinates.

Nonvertical edges use the actual global vertex abscissae. Vertical edges
use all seam event ordinates on their own line. Both are restricted to the
source's clock, retaining its directed traversal even when it decreases.
-/
@[expose] def Edge.segmentParameters (edge : Edge) (xCuts : List Rational) (events : List Canonical) :
    List Rational :=
  if edge.start.x = edge.finish.x then
    PreparedSegmentCuts.crossings edge.start.y (edge.finish.y - edge.start.y)
      ((events.filter (fun point => decide (point.re = edge.start.x))).map Canonical.im)
  else PreparedSegmentCuts.crossings edge.start.x (edge.finish.x - edge.start.x) xCuts

/-- Retain every positive clock interval of the original directed edge. -/
@[expose] def Edge.segments (edge : Edge) (xCuts : List Rational) (events : List Canonical) : List SourceSegment :=
  let partition := AxisPartition.build 0 1 (by decide) (edge.segmentParameters xCuts events)
  (List.ofFn fun index : Fin partition.intervals.length =>
    let interval := partition.intervals[index.val]'index.isLt
    let bounded := partition.interval_bounds (List.getElem_mem index.isLt)
    (⟨edge, interval, bounded.1, bounded.2⟩ : SourceSegment))

/-- An original unit edge clock has at least one positive retained segment. -/
theorem Edge.segments_nonempty (edge : Edge) (xCuts : List Rational) (events : List Canonical) :
    edge.segments xCuts events ≠ [] := by
  let partition := AxisPartition.build 0 1 (by decide) (edge.segmentParameters xCuts events)
  intro empty
  have length := congrArg List.length empty
  unfold segments at length
  dsimp only at length
  rw [OfFn.Basic.length_ofFn] at length
  change partition.intervals.length = 0 at length
  have original : partition.intervals = [] := by
    cases inside : partition.intervals with
    | nil => rfl
    | cons head tail => rw [inside] at length; exact False.elim (Nat.noConfusion length)
  have width := partition.widthSum_eq
  rw [original] at width
  exact (by decide +kernel : (0 : Rational) ≠ 1 - 0) width

/-- Each subsegment retains the same original directed edge occurrence. -/
theorem Edge.segments_edge (edge : Edge) (xCuts : List Rational) (events : List Canonical)
    (segment : SourceSegment) (member : segment ∈ edge.segments xCuts events) :
    segment.edge = edge := by
  obtain ⟨index, same⟩ := OfFn.Basic.mem_ofFn.mp member
  exact (congrArg SourceSegment.edge same).symm

/-- Reading a constant label preserves one label per original list occurrence. -/
private theorem map_constant {Entry Label : Type} (label : Label) :
    ∀ entries : List Entry, (entries.map (fun _ => label)) = List.replicate entries.length label
  | [] => rfl
  | _ :: tail => by
    rw [List.map_cons, List.length_cons, List.replicate_succ, map_constant label tail]

/-- The positive clock subdivision reads one nonempty constant block of the same original edge label. -/
theorem Edge.segments_map_edge (edge : Edge) (xCuts : List Rational) (events : List Canonical) :
    let entries := edge.segments xCuts events
    entries.map SourceSegment.edge = edge :: List.replicate (entries.length - 1) edge := by
  dsimp only
  have same : (edge.segments xCuts events).map SourceSegment.edge =
      (edge.segments xCuts events).map (fun _ => edge) :=
    Map.map_congr_left (fun entry retained => edge.segments_edge xCuts events entry retained)
  rw [same, map_constant]
  cases shape : edge.segments xCuts events with
  | nil => exact False.elim (edge.segments_nonempty xCuts events shape)
  | cons first rest => exact List.replicate_succ

/-- Refine the source loops themselves, preserving each directed occurrence and its original clock. -/
@[expose] def Triangles.sourceLoops (triangles : Triangles saved) : List (List SourceSegment) :=
  List.ofFn fun component : Fin loops.length =>
    (saved.edges.filter fun edge => decide (edge.component = component.val)).flatMap
      (fun edge => edge.segments saved.axis.coordinates triangles.events)

set_option genInjectivity false in
/-- Successive directed exterior segments, including the closing transition of their own component. -/
structure BoundaryStep where
  /-- The ordered endpoints of the incoming directed exterior segment. -/
  incoming : Canonical × Canonical
  /-- The ordered endpoints of the outgoing directed exterior segment. -/
  outgoing : Canonical × Canonical

/-- Compare two directed boundary transitions by their incoming and outgoing endpoints. -/
instance : DecidableEq BoundaryStep
  | ⟨firstIncoming, firstOutgoing⟩, ⟨secondIncoming, secondOutgoing⟩ =>
    if incomingSame : firstIncoming = secondIncoming then
      if outgoingSame : firstOutgoing = secondOutgoing then
        .isTrue (by cases incomingSame; cases outgoingSame; rfl)
      else
        .isFalse (fun same => outgoingSame (congrArg BoundaryStep.outgoing same))
    else
      .isFalse (fun same => incomingSame (congrArg BoundaryStep.incoming same))

/-- Pair one displayed exterior occurrence with its successor, including the closing step. -/
@[expose] def cycleSteps {Entry : Type} (base : Entry) : Entry → List Entry → List (Entry × Entry)
  | current, [] => [(current, base)]
  | current, next :: rest => (current, next) :: cycleSteps base next rest

/-- Read the full original directed cyclic transition word. -/
@[expose] def steps {Entry : Type} : List Entry → List (Entry × Entry)
  | [] => []
  | head :: tail => cycleSteps head head tail

/-- Mapping a cyclic word preserves each retained transition, including its closing transition. -/
private theorem cycleSteps_map {Entry Target : Type} (read : Entry → Target) (base : Entry) :
    ∀ start (tail : List Entry),
      (cycleSteps base start tail).map (fun pair => (read pair.1, read pair.2)) =
        cycleSteps (read base) (read start) (tail.map read)
  | _, [] => rfl
  | start, following :: tail =>
    congrArg (List.cons (read start, read following)) (cycleSteps_map read base following tail)

/-- Mapping the entries of a cycle commutes with reading its retained transitions. -/
private theorem steps_map {Entry Target : Type} (read : Entry → Target) (entries : List Entry) :
    (steps entries).map (fun pair => (read pair.1, read pair.2)) = steps (entries.map read) := by
  cases entries with
  | nil => rfl
  | cons head tail => exact cycleSteps_map read head head tail

/-- A nonempty next block retains its bridge from the previous block's last entry. -/
private theorem cycleSteps_append {Entry : Type} (base next : Entry) (rest : List Entry) :
    ∀ first (tail : List Entry), cycleSteps base first (tail ++ next :: rest) =
      cycleSteps next first tail ++ cycleSteps base next rest
  | _, [] => rfl
  | first, following :: tail =>
    congrArg (List.cons (first, following)) (cycleSteps_append base next rest following tail)

/-- A constant block has its internal transitions followed by one transition to the next block. -/
private theorem cycleSteps_replicate {Entry : Type} (base entry : Entry) :
    ∀ length, cycleSteps base entry (List.replicate length entry) =
      List.replicate length (entry, entry) ++ [(entry, base)]
  | 0 => rfl
  | length + 1 => by
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (List.cons (entry, entry)) (cycleSteps_replicate base entry length)

/-- The cyclic word of a displayed source component retains every directed side transition. -/
def Edge.transitions (sides : List Edge) : List (Edge × Edge) := steps sides

/-- The exact cyclic successor is the next entry of the displayed word, including its final return. -/
private theorem cycleSteps_zip {Entry : Type} (base : Entry) :
    ∀ (start : Entry) (tail : List Entry),
      cycleSteps base start tail = List.zip (start :: tail) (tail ++ [base])
  | _, [] => rfl
  | start, next :: rest => congrArg (List.cons (start, next)) (cycleSteps_zip base next rest)

/-- Reading any labels of the original sides preserves their directed cyclic transitions. -/
theorem Edge.transitions_map {Value : Type} (sides : List Edge) (read : Edge → Value) :
    let labels := sides.map read
    (Edge.transitions sides).map (fun pair => (read pair.1, read pair.2)) =
      List.zip labels (labels.tail ++ labels.take 1) := by
  change (steps sides).map (fun pair => (read pair.1, read pair.2)) = _
  rw [steps_map]
  cases sides with
  | nil => rfl
  | cons first tail => exact cycleSteps_zip (read first) (read first) (tail.map read)

/-- Repeating each label adds only internal transitions before its original outgoing transition. -/
private theorem cycleSteps_blocks {Entry : Type} (count : Entry → Nat) (base : Entry) :
    ∀ (start : Entry) (remaining : List Entry),
      cycleSteps base start (List.replicate (count start) start ++
        remaining.flatMap (fun entry => entry :: List.replicate (count entry) entry)) =
      (cycleSteps base start remaining).flatMap
        (fun pair => List.replicate (count pair.1) (pair.1, pair.1) ++ [pair])
  | start, [] => by
    change cycleSteps base start (List.replicate (count start) start ++ []) =
      (List.replicate (count start) (start, start) ++ [(start, base)]) ++ []
    rw [Append.append_nil, Append.append_nil, cycleSteps_replicate]
  | start, next :: rest => by
    rw [Flatten.flatMap_cons]
    change cycleSteps base start (List.replicate (count start) start ++ next ::
        (List.replicate (count next) next ++
          rest.flatMap (fun entry => entry :: List.replicate (count entry) entry))) =
      ((start, next) :: cycleSteps base next rest).flatMap
        (fun pair => List.replicate (count pair.1) (pair.1, pair.1) ++ [pair])
    rw [cycleSteps_append, cycleSteps_replicate, cycleSteps_blocks count base next rest]
    rfl

/-- Reading the incoming slot of each transition recovers its full original cycle order. -/
private theorem cycleSteps_first {Entry : Type} (base : Entry) :
    ∀ start (tail : List Entry), (cycleSteps base start tail).map Prod.fst = start :: tail
  | _, [] => rfl
  | start, following :: tail => congrArg (List.cons start) (cycleSteps_first base following tail)

/-- Every original incoming occurrence appears once in the same order in the cycle transitions. -/
theorem steps_first {Entry : Type} (entries : List Entry) : (steps entries).map Prod.fst = entries := by
  cases entries with
  | nil => rfl
  | cons head tail => exact cycleSteps_first head head tail

/-- Both transition occurrences come from the original cyclic word. -/
private theorem cycleSteps_members {Entry : Type} (base : Entry) (pair : Entry × Entry) :
    ∀ first (tail : List Entry), pair ∈ cycleSteps base first tail →
      pair.1 ∈ first :: tail ∧ pair.2 ∈ base :: first :: tail
  | first, [], member => by
    rcases Membership.mem_cons.mp member with same | impossible
    · cases same
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · cases impossible
  | first, following :: tail, member => by
    rcases Membership.mem_cons.mp member with same | retained
    · cases same
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · obtain ⟨source, target⟩ := cycleSteps_members base pair following tail retained
      refine ⟨List.mem_cons_of_mem first source, ?_⟩
      rcases Membership.mem_cons.mp target with same | tailMember
      · exact Membership.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tailMember)

/-- Both endpoints of a reported cycle transition belong to its original displayed list. -/
private theorem steps_members {Entry : Type} (entries : List Entry) (pair : Entry × Entry)
    (member : pair ∈ steps entries) : pair.1 ∈ entries ∧ pair.2 ∈ entries := by
  cases entries with
  | nil => cases member
  | cons head tail =>
    obtain ⟨first, last⟩ := cycleSteps_members head pair head tail member
    refine ⟨first, ?_⟩
    rcases Membership.mem_cons.mp last with same | retained
    · exact Membership.mem_cons.mpr (.inl same)
    · exact retained

/-- A cycle whose adjacent entries follow a map pairs each entry with that map's value. -/
private theorem cycleSteps_forward {Entry : Type} (next : Entry → Entry) (base : Entry) :
    ∀ first (tail : List Entry), (first :: tail).IsChain (fun left right => next left = right) →
      next (tail.getLastD first) = base →
      cycleSteps base first tail = (first :: tail).map (fun source => (source, next source))
  | first, [], _, returned => by
    change [(first, base)] = [(first, next first)]
    rw [show next first = base from returned]
  | first, following :: tail, chain, returned => by
    cases chain with
    | cons_cons adjacent rest =>
      rw [List.getLastD_cons] at returned
      change (first, following) :: cycleSteps base following tail =
        (first, next first) :: ((following :: tail).map (fun source => (source, next source)))
      rw [adjacent, cycleSteps_forward next base following tail rest returned]

/-- The cyclic readback of a checked original orbit uses its actual successor on each slot. -/
private theorem steps_orbit {count : Nat} {bijection : Bijection count count} {start : Fin count}
    (orbit : Orbit bijection start) :
    steps orbit.nodes = orbit.nodes.map (fun slot => (slot, bijection.forward slot)) := by
  have chain : orbit.nodes.IsChain (fun left right => bijection.forward left = right) := by
    apply Chain.of_steps
    intro index successor
    let current : Fin orbit.length := Fin.cast orbit.nodes_length index
    have following : index.val + 1 < orbit.length := orbit.nodes_length ▸ successor
    have next : orbit.nextIndex current = ⟨index.val + 1, following⟩ := by
      unfold Orbit.nextIndex
      exact dite_eq_left following
    have adj := orbit.node_nextIndex current
    rw [next] at adj
    exact adj.symm
  let final : Fin orbit.length := ⟨orbit.length - 1, by have positive := orbit.positive; omega0⟩
  have terminal : final.val + 1 = orbit.length := by
    have positive := orbit.positive
    change orbit.length - 1 + 1 = orbit.length
    omega0
  have last := orbit.node_nextIndex final
  have next : orbit.nextIndex final = ⟨0, orbit.positive⟩ := by
    unfold Orbit.nextIndex
    exact dite_eq_right (fun inside => Nat.ne_of_lt inside terminal)
  rw [next, orbit.node_zero] at last
  have closing : bijection.forward (orbit.nodes.getLastD start) = start := by
    have same := getElem_eq_getLastD orbit.nodes final.val
      (orbit.nodes_length.symm ▸ final.isLt) (terminal.trans orbit.nodes_length.symm) start
    exact (congrArg bijection.forward same.symm).trans last.symm
  cases original : orbit.nodes with
  | nil => exact rfl
  | cons first tail =>
    have same : first = start := by
      have begin := orbit.node_zero
      unfold Orbit.node at begin
      exact (List.getElem_of_eq (i := 0) original (orbit.nodes_length.symm ▸ orbit.positive)).symm.trans begin
    cases same
    rw [original] at chain closing
    rw [List.getLastD_cons] at closing
    exact cycleSteps_forward bijection.forward start start tail chain closing

/-- Map the entries inside each retained flat-map block. -/
private theorem map_flatMap {Entry Item Target : Type} (read : Item → Target) (block : Entry → List Item) :
    ∀ entries : List Entry, (entries.flatMap block).map read =
      entries.flatMap (fun entry => (block entry).map read)
  | [] => rfl
  | head :: tail => by
    rw [Flatten.flatMap_cons, Map.map_append, map_flatMap read block tail]
    rfl

/-- Each pair retains both original directed subsegments and their exact input clocks. -/
@[expose] def Triangles.sourceTransitions (triangles : Triangles saved) : List (SourceSegment × SourceSegment) :=
  triangles.sourceLoops.flatMap steps

/-- A single closed source loop with three ordered edges has one switch between each pair of edge blocks.

Each internal transition keeps the original directed edge label at both
ends. The three cross-edge transitions keep the original input order and
close the last edge back to the first. The intervening clock cuts are
exactly those of the original positive segment lists.
-/
theorem Triangles.sourceTransitions_threeEdges (triangles : Triangles saved)
    (single : loops.length = 1) (a b c : Edge) (original : saved.edges = [a, b, c])
    (componentA : a.component = 0) (componentB : b.component = 0) (componentC : c.component = 0) :
    let cuts := saved.axis.coordinates
    let count (edge : Edge) := (edge.segments cuts triangles.events).length - 1
    (triangles.sourceTransitions.map (fun pair => (pair.1.edge, pair.2.edge))) =
      List.replicate (count a) (a, a) ++ ([(a, b)] ++
        (List.replicate (count b) (b, b) ++ ([(b, c)] ++
          (List.replicate (count c) (c, c) ++ [(c, a)])))) := by
  let block (edge : Edge) := edge.segments saved.axis.coordinates triangles.events
  have loop_eq : triangles.sourceLoops = [block a ++ (block b ++ block c)] := by
    unfold sourceLoops
    rw [single, OfFn.Basic.ofFn_succ, List.ofFn_zero]
    change [saved.edges.filter (fun edge => decide (edge.component = 0)) |>.flatMap block] = _
    have readback := congrArg (fun occurrences : List Edge =>
      [occurrences.filter (fun edge => decide (edge.component = 0)) |>.flatMap block]) original
    refine readback.trans ?_
    let filterEdge : Edge → Bool := fun edge => decide (edge.component = 0)
    rw [Filter.filter_cons_of_pos (predicate := filterEdge) (decide_eq_true componentA),
      Filter.filter_cons_of_pos (predicate := filterEdge) (decide_eq_true componentB),
      Filter.filter_cons_of_pos (predicate := filterEdge) (decide_eq_true componentC)]
    change [block a ++ (block b ++ (block c ++ []))] = _
    rw [Append.append_nil]
  unfold sourceTransitions
  rw [loop_eq]
  change (steps (block a ++ (block b ++ block c)) ++ []).map _ = _
  rw [Append.append_nil, steps_map, Map.map_append, Map.map_append,
    a.segments_map_edge, b.segments_map_edge, c.segments_map_edge]
  dsimp only
  let as := List.replicate ((block a).length - 1) a
  let bs := List.replicate ((block b).length - 1) b
  let cs := List.replicate ((block c).length - 1) c
  change cycleSteps a a (as ++ b :: (bs ++ c :: cs)) = _
  rw [cycleSteps_append, cycleSteps_append, cycleSteps_replicate, cycleSteps_replicate, cycleSteps_replicate]
  simp only [Append.append_assoc]
  rfl

/-- The original corner transitions of the directed input loops, each closed separately. -/
def Prepared.originalTransitions (saved : Prepared loops) : List (Edge × Edge) :=
  (List.ofFn fun component : Fin loops.length =>
    Edge.transitions (saved.edges.filter fun edge => decide (edge.component = component.val))).flatMap id

/-- Every original polygon transition belongs to its exact independently closed directed component. -/
theorem Prepared.originalTransitions_components (saved : Prepared loops) :
    saved.originalTransitions =
      (List.ofFn fun index : Fin loops.length =>
        Edge.transitions (Vertical.edges [loops.get index] index.val)).flatMap id := by
  unfold originalTransitions
  apply congrArg (fun rows : List (List (Edge × Edge)) => rows.flatMap id)
  apply OfFn.Basic.ofFn_congr
  intro index
  rw [saved.edges_eq]
  exact congrArg Edge.transitions (by
    have read := edges_filter_component loops 0 index
    rw [Nat.zero_add] at read
    exact read)

/-- On a single input component the original transition word is that component's directed corner word. -/
theorem Prepared.originalTransitions_single (saved : Prepared loops) (single : loops.length = 1) :
    saved.originalTransitions = Edge.transitions (saved.edges.filter (fun edge => decide (edge.component = 0))) := by
  unfold originalTransitions
  rw [single, OfFn.Basic.ofFn_succ, List.ofFn_zero]
  change Edge.transitions (saved.edges.filter (fun edge => decide (edge.component = 0))) ++ [] = _
  exact Append.append_nil _

/-- Two displayed loops retain both original directed corner words, including separate returns. -/
theorem Prepared.originalTransitions_two {first last : List (Point Rational)} (saved : Prepared [first, last]) :
    saved.originalTransitions = Edge.transitions (Vertical.edges [first] 0) ++
      Edge.transitions (Vertical.edges [last] 1) := by
  unfold originalTransitions
  rw [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero]
  change Edge.transitions (saved.edges.filter (fun edge => decide (edge.component = 0))) ++
    (Edge.transitions (saved.edges.filter (fun edge => decide (edge.component = 1))) ++ []) = _
  rw [saved.edges_eq, (edges_two_filters first last).1, (edges_two_filters first last).2, Append.append_nil]

/-- Expanding one original component's positive side clocks only inserts equal-side transitions. -/
private theorem clockSteps_edges (triangles : Triangles saved) (sides : List Edge) :
    let block := fun edge : Edge => edge.segments saved.axis.coordinates triangles.events
    let count := fun edge : Edge => (block edge).length - 1
    (steps (sides.flatMap block)).map (fun pair => (pair.1.edge, pair.2.edge)) =
      (Edge.transitions sides).flatMap (fun pair => List.replicate (count pair.1) (pair.1, pair.1) ++ [pair]) := by
  let block := fun edge : Edge => edge.segments saved.axis.coordinates triangles.events
  let count := fun edge : Edge => (block edge).length - 1
  have blocks : (sides.flatMap block).map SourceSegment.edge =
      sides.flatMap (fun edge => edge :: List.replicate (count edge) edge) := by
    rw [map_flatMap]
    exact Flatten.flatMap_congr_direct _ _ _ (fun edge _ => edge.segments_map_edge _ _)
  change (steps (sides.flatMap block)).map (fun pair => (pair.1.edge, pair.2.edge)) = _
  rw [steps_map, blocks]
  cases sides with
  | nil => rfl
  | cons first tail => exact cycleSteps_blocks count first first tail

/-- All original components keep their own exact corner turns when their edge clocks are refined.

Only equal-label steps inside one positive directed side are inserted.
In particular there is no new transition between two different original
components, and each original component's closing corner stays in its order.
-/
theorem Triangles.sourceTransitions_original (triangles : Triangles saved) :
    let count := fun edge : Edge => (edge.segments saved.axis.coordinates triangles.events).length - 1
    triangles.sourceTransitions.map (fun pair => (pair.1.edge, pair.2.edge)) =
      saved.originalTransitions.flatMap (fun pair => List.replicate (count pair.1) (pair.1, pair.1) ++ [pair]) := by
  let block := fun edge : Edge => edge.segments saved.axis.coordinates triangles.events
  let fine := fun component : Fin loops.length =>
    (saved.edges.filter fun edge => decide (edge.component = component.val)).flatMap block
  let corners := fun component : Fin loops.length =>
    Edge.transitions (saved.edges.filter fun edge => decide (edge.component = component.val))
  let label := fun pair : SourceSegment × SourceSegment => (pair.1.edge, pair.2.edge)
  let expand := fun pair : Edge × Edge => List.replicate ((block pair.1).length - 1) (pair.1, pair.1) ++ [pair]
  let indices := List.ofFn fun component : Fin loops.length => component
  change ((List.ofFn fine).flatMap steps).map label = ((List.ofFn corners).flatMap id).flatMap expand
  rw [map_flatMap, Flatten.flatMap_assoc_direct]
  have fineWord : List.ofFn fine = indices.map fine :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin loops.length => index) (transform := fine)).symm
  have cornerWord : List.ofFn corners = indices.map corners :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin loops.length => index) (transform := corners)).symm
  rw [fineWord, cornerWord, Flatten.flatMap_map, Flatten.flatMap_map]
  exact Flatten.flatMap_congr_direct _ _ indices (fun component _ => clockSteps_edges triangles _)

/-- Specialize the original clock-expansion readback to one input boundary component. -/
theorem Triangles.sourceTransitions_edges (triangles : Triangles saved) (single : loops.length = 1) :
    let sides := saved.edges.filter (fun edge => decide (edge.component = 0))
    let count := fun edge : Edge => (edge.segments saved.axis.coordinates triangles.events).length - 1
    triangles.sourceTransitions.map (fun pair => (pair.1.edge, pair.2.edge)) =
      (Edge.transitions sides).flatMap (fun pair => List.replicate (count pair.1) (pair.1, pair.1) ++ [pair]) := by
  have result := triangles.sourceTransitions_original
  dsimp only at result
  rw [saved.originalTransitions_single single] at result
  exact result

/-- Every original cyclic transition retains two directed edges of the original prepared source polygon. -/
theorem Triangles.sourceTransition_edges (triangles : Triangles saved)
    (index : Fin triangles.sourceTransitions.length) :
    let pair := triangles.sourceTransitions.get index
    pair.1.edge ∈ saved.edges ∧ pair.2.edge ∈ saved.edges := by
  let pair := triangles.sourceTransitions.get index
  have member : pair ∈ triangles.sourceLoops.flatMap steps := List.getElem_mem index.isLt
  obtain ⟨loop, inLoops, inLoop⟩ := Flatten.mem_flatMap.mp member
  obtain ⟨first, last⟩ := steps_members loop pair inLoop
  unfold sourceLoops at inLoops
  obtain ⟨component, component_eq⟩ := OfFn.Basic.mem_ofFn.mp inLoops
  have retained (segment : SourceSegment) (uses : segment ∈ loop) : segment.edge ∈ saved.edges := by
    rw [← component_eq] at uses
    obtain ⟨edge, original, piece⟩ := Flatten.mem_flatMap.mp uses
    rw [edge.segments_edge _ _ segment piece]
    exact (Filter.mem_filter.mp original).1
  exact ⟨retained _ first, retained _ last⟩

/-- The independently refined input loops' directed transitions on their original segment clocks. -/
def Triangles.sourceSteps (triangles : Triangles saved) : List BoundaryStep :=
  triangles.sourceLoops.flatMap fun loop =>
    (steps (loop.map SourceSegment.endpoints)).map fun pair => ⟨pair.1, pair.2⟩

/-- Read the physical endpoint pairs of the same two retained input clocks. -/
@[expose] def SourceSegment.transitionEndpoints (pair : SourceSegment × SourceSegment) : BoundaryStep :=
  ⟨pair.1.endpoints, pair.2.endpoints⟩

/-- The original acceptance word is the endpoint readback from its clocked occurrences. -/
theorem Triangles.sourceSteps_eq (triangles : Triangles saved) :
    triangles.sourceSteps = triangles.sourceTransitions.map SourceSegment.transitionEndpoints := by
  rw [sourceSteps, sourceTransitions, map_flatMap]
  exact Flatten.flatMap_congr_direct _ _ _ fun loop _ => by
    rw [← steps_map SourceSegment.endpoints loop, Map.map_map]
    rfl

/-- Read an actual retained surface boundary slot as its ordered physical endpoints. -/
@[expose] def Triangles.boundaryEdge (triangles : Triangles saved)
    (index : Fin triangles.mesh.triangulation.boundary.length) : Canonical × Canonical :=
  let edge := triangles.mesh.triangulation.boundary[index.val]'index.isLt
  (triangles.mesh.coordinate edge.start, triangles.mesh.coordinate edge.finish)

/-- The two indexed boundary endpoints are those of the actual incident oriented corner. -/
theorem Triangles.Surface.boundaryEdge_corner (surface : triangles.Surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    let corner := surface.manifold.incidence.corner (.boundary slot)
    triangles.boundaryEdge slot = (triangles.mesh.coordinate corner.vertex,
      triangles.mesh.coordinate corner.next.vertex) := by
  dsimp only
  exact (congrArg (fun edge : Stokes.OrientedEdge triangles.mesh.vertices.length =>
    (triangles.mesh.coordinate edge.start, triangles.mesh.coordinate edge.finish))
    (surface.manifold.incidence.corner_edge (.boundary slot))).symm

/-- Each actual boundary transition retains incoming and outgoing slots in its original component. -/
def Triangles.Surface.exteriorTransitions (surface : triangles.Surface) :
    List (Fin triangles.mesh.triangulation.boundary.length × Fin triangles.mesh.triangulation.boundary.length) :=
  surface.boundary.decomposition.components.flatMap (fun component => steps component.nodes)

/-- The first entries are the original boundary slots in their checked component order. -/
theorem Triangles.Surface.exteriorTransitions_first (surface : triangles.Surface) :
    surface.exteriorTransitions.map Prod.fst =
      surface.boundary.decomposition.components.flatMap (fun component => component.nodes) := by
  rw [exteriorTransitions, map_flatMap]
  exact Flatten.flatMap_congr_direct _ _ _ (fun component _ => steps_first component.nodes)

/-- The same retained actual transitions pair each incoming slot with its checked successor. -/
theorem Triangles.Surface.exteriorTransitions_eq (surface : triangles.Surface) :
    surface.exteriorTransitions =
      (surface.boundary.decomposition.components.flatMap (fun component => component.nodes)).map
        (fun slot => (slot, surface.boundary.traversal.forward slot)) := by
  rw [exteriorTransitions, map_flatMap]
  exact Flatten.flatMap_congr_direct _ _ _ (fun component _ => steps_orbit component.orbit)

/-- The second slot of any actual transition is the checked boundary successor of its first slot. -/
theorem Triangles.Surface.exteriorTransition_forward (surface : triangles.Surface)
    (index : Fin surface.exteriorTransitions.length) :
    let pair := surface.exteriorTransitions.get index
    pair.2 = surface.boundary.traversal.forward pair.1 := by
  let pair := surface.exteriorTransitions.get index
  have member : pair ∈ surface.exteriorTransitions := List.getElem_mem index.isLt
  rw [surface.exteriorTransitions_eq] at member
  obtain ⟨slot, _, same⟩ := Map.mem_map.mp member
  change pair.2 = surface.boundary.traversal.forward pair.1
  rw [← same]

/-- Read the physical endpoints of the two actual boundary slots. -/
@[expose] def Triangles.transitionEndpoints (triangles : Triangles saved)
    (pair : Fin triangles.mesh.triangulation.boundary.length × Fin triangles.mesh.triangulation.boundary.length) :
    BoundaryStep :=
  ⟨triangles.boundaryEdge pair.1, triangles.boundaryEdge pair.2⟩

/-- The actual checked surface traversal's directed transitions, including the closing turns at holes. -/
def Triangles.Surface.exteriorSteps (surface : triangles.Surface) : List BoundaryStep :=
  surface.boundary.decomposition.components.flatMap
    (fun component => (steps (component.nodes.map triangles.boundaryEdge)).map fun pair => ⟨pair.1, pair.2⟩)

/-- The checked exterior word reads the same ordered endpoint pairs from the actual slots. -/
theorem Triangles.Surface.exteriorSteps_eq (surface : triangles.Surface) :
    surface.exteriorSteps = surface.exteriorTransitions.map triangles.transitionEndpoints := by
  rw [exteriorSteps, exteriorTransitions, map_flatMap]
  exact Flatten.flatMap_congr_direct _ _ _ fun component _ => by
    rw [← steps_map triangles.boundaryEdge component.nodes, Map.map_map]
    rfl

/-- The bounded displayed entry belongs to the supplied target list. -/
private def Included (source target : List BoundaryStep) (index : Fin source.length) : Prop :=
  source[index.val]'index.isLt ∈ target

/-- Decide exact membership of an original directed step in the other inventory. -/
private instance (source target : List BoundaryStep) (index : Fin source.length) :
    Decidable (Included source target index) := by
  unfold Included
  exact Membership.decideEq _ _

/-- Convert the finite original occurrence checks to membership of every displayed step. -/
private theorem included_members {source target : List BoundaryStep}
    (checks : ∀ index, Included source target index) {step : BoundaryStep} (member : step ∈ source) :
    step ∈ target := by
  obtain ⟨index, bound, retained⟩ := Membership.getElem_of_mem member
  have check : source[index]'bound ∈ target := checks ⟨index, bound⟩
  exact retained ▸ check

set_option genInjectivity false in
/-- The actual and original exterior step inventories agree once, or a concrete check has failed.

A successful permutation preserves every directed segment and its next
segment, including transitions at original corners and seam subdivisions.
-/
inductive Triangles.Exterior (surface : triangles.Surface) where
  /-- The ordered successor transitions agree as complete occurrence inventories. -/
  | matched (steps : List.Perm triangles.sourceSteps surface.exteriorSteps)
  /-- The source loop transitions repeat a full directed step. -/
  | duplicateSource (violation : ¬ triangles.sourceSteps.Nodup)
  /-- The generated surface repeats a full directed step. -/
  | duplicateActual (violation : ¬ surface.exteriorSteps.Nodup)
  /-- An original directed step was omitted from the generated surface's exterior. -/
  | missing (step : Fin triangles.sourceSteps.length)
      (violation : triangles.sourceSteps[step.val]'step.isLt ∉ surface.exteriorSteps)
  /-- A generated exterior step is absent from the original directed loops. -/
  | extra (step : Fin surface.exteriorSteps.length)
      (violation : surface.exteriorSteps[step.val]'step.isLt ∉ triangles.sourceSteps)

constructive_injectivity Triangles.Exterior

/-- Compare the original refined source loops against the same accepted topology's ordered boundary traversal. -/
def Triangles.Surface.checkExterior (surface : triangles.Surface) : triangles.Exterior surface :=
  let source := triangles.sourceSteps
  let actual := surface.exteriorSteps
  if sourceUnique : source.Nodup then
    if actualUnique : actual.Nodup then
      match Purelib.Data.Fin.Check.check (Included source actual) with
      | .invalid step notMember => .missing step notMember
      | .valid sourceCovered =>
          match Purelib.Data.Fin.Check.check (Included actual source) with
          | .invalid step notMember => .extra step notMember
          | .valid actualCovered =>
              .matched (Permutation.of_nodup_mem_iff sourceUnique actualUnique (fun step =>
                ⟨included_members sourceCovered (step := step), included_members actualCovered (step := step)⟩))
    else .duplicateActual actualUnique
  else .duplicateSource sourceUnique

set_option genInjectivity false in
/-- The original loop geometry, compact affine triangulation and actual checked exterior.

The mesh's original incidence computes Euler characteristic. The checked
transition inventory accounts for every original exterior segment and turn,
including separately oriented holes.
-/
structure Region (loops : List (List (Point Rational))) where
  /-- The original checked chamber sweep. -/
  sweep : Prepared loops
  /-- The retained indexed affine triangulation of those chambers. -/
  triangles : Triangles sweep
  /-- The actual checked gluing, links and boundary cycles of the same mesh. -/
  surface : triangles.Surface
  /-- The strict interiors of the actual generated triangles are pairwise disjoint. -/
  disjoint : Triangles.Disjoint triangles
  /-- The original input loops' refined transitions agree with the surface exterior. -/
  exterior : List.Perm triangles.sourceSteps surface.exteriorSteps

constructive_injectivity Region

/-- The checked region matches its clocked input transitions to its actual boundary transitions. -/
private theorem Region.exteriorClockPermutation (region : Region loops) :
    List.Perm (region.triangles.sourceTransitions.map SourceSegment.transitionEndpoints)
      (region.surface.exteriorTransitions.map region.triangles.transitionEndpoints) := by
  rw [← region.triangles.sourceSteps_eq, ← region.surface.exteriorSteps_eq]
  exact region.exterior

/-- Match each original clocked transition to the actual incoming and outgoing boundary slots.

The region's checked permutation supplies equality of occurrence counts.
The finite matching retains each original directed source segment and its
successor, without merging equal-valued occurrences.
-/
def Region.exteriorClockBijection (region : Region loops) :
    Bijection region.triangles.sourceTransitions.length region.surface.exteriorTransitions.length :=
  let source := region.triangles.sourceTransitions
  let actual := region.surface.exteriorTransitions
  let correspondence := Permutation.bijection (source.map SourceSegment.transitionEndpoints)
    (actual.map region.triangles.transitionEndpoints) region.exteriorClockPermutation
  let sourceIndex := Bijection.cast (Map.length_map SourceSegment.transitionEndpoints source).symm
  let actualIndex := Bijection.cast (Map.length_map region.triangles.transitionEndpoints actual)
  actualIndex.comp (correspondence.comp sourceIndex)

/-- The matched original clock and actual slot have the identical directed endpoint transition. -/
theorem Region.exteriorClockBijection_endpoints (region : Region loops)
    (index : Fin region.triangles.sourceTransitions.length) :
    region.triangles.transitionEndpoints
        (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)) =
      SourceSegment.transitionEndpoints (region.triangles.sourceTransitions.get index) := by
  unfold exteriorClockBijection
  dsimp only
  rw [Bijection.comp_forward, Bijection.comp_forward, Bijection.cast_forward, Bijection.cast_forward]
  let source := region.triangles.sourceTransitions
  let actual := region.surface.exteriorTransitions
  let mapped := Fin.cast (Map.length_map SourceSegment.transitionEndpoints source).symm index
  have readback := Permutation.bijection_value (source.map SourceSegment.transitionEndpoints)
    (actual.map region.triangles.transitionEndpoints) region.exteriorClockPermutation mapped
  exact (Map.getElem_map _ _ _ _ _).symm.trans (readback.trans (Map.getElem_map _ _ _ _ _))

set_option genInjectivity false in
/-- Bounded exact decomposition from original oriented rational polygon loops. -/
inductive Region.Preparation (loops : List (List (Point Rational))) where
  /-- The region retains the original sweep, accepted affine faces and checked source boundary. -/
  | ready (region : Region loops)
  /-- The original source or sweep conditions failed. -/
  | sweep (attempt : Vertical.Preparation loops) (unaccepted : match attempt with
      | .ready _ => False
      | _ => True)
  /-- The original generated triangulation has a witnessed orientation or link failure. -/
  | triangles (sweep : Prepared loops) (triangles : Triangles sweep)
      (attempt : triangles.Preparation) (unaccepted : match attempt with
        | .ready _ => False
        | _ => True)
  /-- The two original faces were not separated by the tested rational projection axes. -/
  | separation (sweep : Prepared loops) (triangles : Triangles sweep)
      (surface : triangles.Surface) (pair : Fin triangles.faces.length × Fin triangles.faces.length)
      (violation : ¬ triangles.Separated pair)
  /-- The actual manifold boundary did not pass the original source exterior check. -/
  | exterior (sweep : Prepared loops) (triangles : Triangles sweep)
      (surface : triangles.Surface) (attempt : triangles.Exterior surface) (unaccepted : match attempt with
        | .matched _ => False
        | _ => True)

constructive_injectivity Region.Preparation

/-- Generate and check the polygon chambers, common affine faces, topology and original directed exterior. -/
def Region.prepare (loops : List (List (Point Rational))) : Region.Preparation loops :=
  match Vertical.prepare loops with
  | .ready sweep =>
      let triangles := sweep.triangulate
      match triangles.prepare with
      | .ready surface =>
          match triangles.checkDisjoint surface with
          | .unresolved pair violation => .separation sweep triangles surface pair violation
          | .clear disjoint =>
            match surface.checkExterior with
            | .matched matched => .ready ⟨sweep, triangles, surface, disjoint, matched⟩
            | .duplicateSource violation => .exterior sweep triangles surface (.duplicateSource violation) True.intro
            | .duplicateActual violation => .exterior sweep triangles surface (.duplicateActual violation) True.intro
            | .missing step violation => .exterior sweep triangles surface (.missing step violation) True.intro
            | .extra step violation => .exterior sweep triangles surface (.extra step violation) True.intro
      | .orientation face violation => .triangles sweep triangles (.orientation face violation) True.intro
      | .topology attempt violation => .triangles sweep triangles (.topology attempt violation) True.intro
  | .shortLoop index violation => .sweep (.shortLoop index violation) True.intro
  | .constantEdge index violation => .sweep (.constantEdge index violation) True.intro
  | .horizontal violation => .sweep (.horizontal violation) True.intro
  | .chamber edges same axis span member attempt violation =>
      .sweep (.chamber edges same axis span member attempt violation) True.intro

end Purelib.Geometry.Rational.Polygon.Vertical

end
