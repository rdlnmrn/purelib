module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed
public import Purelib.Integration.Partition.Interval
import Purelib.Data.List.Fold
import Purelib.Tactic.QuotientFreeOmega

/-!
# Mixed traversals of original restrictions

Each occurrence uses the original coordinate polynomials and its own actual
forward comparison or descending reversal. An endpoint chain retains the
original parameter meetings, including repeated and stationary occurrences.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {parameter : Rational} {Item : Type}

/-- The initial direction is normalized from the original edge's initial value. -/
theorem Entry.initial_value {edge : PolynomialEdge} (entry : Entry edge parameter) :
    entry.initial.value = Direction.normalizedPair (Path.value edge parameter edge.start) := by
  cases entry with
  | forward scan =>
    have reading := congrArg Direction.value scan.traversal.initial.direction_eq
    change Direction.normalizedPair (Path.value edge parameter scan.interval.lower) = _ at reading
    exact reading.symm.trans
      (congrArg (fun time => Direction.normalizedPair (Path.value edge parameter time)) scan.start_eq)
  | descending reversal =>
    have reading := congrArg Direction.value reversal.original.traversal.terminal.direction_eq
    change Direction.normalizedPair (Path.value edge.reverse parameter reversal.original.interval.upper) = _ at reading
    exact reading.symm.trans
      (congrArg (fun time => Direction.normalizedPair (Path.value edge.reverse parameter time))
        reversal.original.stop_eq)

/-- The terminal direction is normalized from the original edge's terminal value. -/
theorem Entry.terminal_value {edge : PolynomialEdge} (entry : Entry edge parameter) :
    entry.terminal.value = Direction.normalizedPair (Path.value edge parameter edge.stop) := by
  cases entry with
  | forward scan =>
    have reading := congrArg Direction.value scan.traversal.terminal.direction_eq
    change Direction.normalizedPair (Path.value edge parameter scan.interval.upper) = _ at reading
    exact reading.symm.trans
      (congrArg (fun time => Direction.normalizedPair (Path.value edge parameter time)) scan.stop_eq)
  | descending reversal =>
    have reading := congrArg Direction.value reversal.original.traversal.initial.direction_eq
    change Direction.normalizedPair (Path.value edge.reverse parameter reversal.original.interval.lower) = _ at reading
    exact reading.symm.trans
      (congrArg (fun time => Direction.normalizedPair (Path.value edge.reverse parameter time))
        reversal.original.start_eq)

/-- Transport an interval chain through exact endpoint readings. -/
private theorem endpoints_of_values {Value : Type} (intervals : Item → EndpointInterval)
    (initial terminal : Item → Direction parameter) (position : Rational → Value)
    (read : Direction parameter → Value) (injective : ∀ {a b}, read a = read b → a = b)
    (initialValue : ∀ item, read (initial item) = position (intervals item).start)
    (terminalValue : ∀ item, read (terminal item) = position (intervals item).finish)
    (items : List Item) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (items.map intervals))
    (first last : Direction parameter) (firstValue : read first = position start)
    (lastValue : read last = position finish) : PathEndpoints initial terminal items first last := by
  induction items generalizing start first with
  | nil =>
    cases chain
    have same : first = last := injective (firstValue.trans lastValue.symm)
    cases same
    exact .nil last
  | cons item remaining ih =>
    change EndpointInterval.Chain start finish (intervals item :: remaining.map intervals) at chain
    generalize actual : intervals item = interval at chain
    cases interval with
    | mk initialTime middle =>
      cases chain with
      | cons rest =>
        have firstTime : (intervals item).start = start := congrArg EndpointInterval.start actual
        have lastTime : (intervals item).finish = middle := congrArg EndpointInterval.finish actual
        have firstEq : first = initial item := injective
          (firstValue.trans ((initialValue item).trans (congrArg position firstTime)).symm)
        have lastRead : read (terminal item) = position middle :=
          (terminalValue item).trans (congrArg position lastTime)
        exact (PathEndpoints.cons (ih middle rest (terminal item) lastRead)).castStart firstEq.symm

/-- An original interval chain determines the actual mixed-entry direction path.

Both boundary directions are normalized from the same original polynomial
edge. The proof retains the supplied entries and allows every orientation,
including stationary and repeated intervals and the empty chain.
-/
theorem restrictions_endpoints (edge : PolynomialEdge) (intervals : Item → EndpointInterval)
    (entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) parameter)
    (items : List Item) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (items.map intervals))
    (first last : Direction parameter)
    (firstValue : first.value = Direction.normalizedPair (Path.value edge parameter start))
    (lastValue : last.value = Direction.normalizedPair (Path.value edge parameter finish)) :
    PathEndpoints (fun item => (entries item).initial) (fun item => (entries item).terminal)
      items first last := by
  apply endpoints_of_values intervals (fun item => (entries item).initial)
    (fun item => (entries item).terminal) (fun time => Direction.normalizedPair (Path.value edge parameter time))
    Direction.value (fun same => Direction.ext same) ?_ ?_ items start finish chain first last firstValue lastValue
  · intro item
    exact (entries item).initial_value
  · intro item
    exact (entries item).terminal_value

/-- The raw index of an actual mixed entry retains both original endpoint phases and its signed crossing. -/
theorem Entry.raw_eq {edge : PolynomialEdge} (entry : Entry edge parameter) :
    edge.doubledWinding = Winding.quarterPhase edge edge.stop - Winding.quarterPhase edge edge.start +
      4 * entry.crossings := by
  cases entry with
  | forward comparison => exact comparison.raw_eq
  | descending reversal => exact reversal.raw_eq

/-- The ordered mixed crossings and original endpoint phases reconstruct the raw index of a restriction.

The scalar chain binds every entry to its actual interval of the same original
edge. It permits arbitrary reversals, repeated visits and stationary intervals;
the empty chain has identical endpoints. No crossing count is supplied.
-/
theorem restrictions_raw (edge : PolynomialEdge) (intervals : Item → EndpointInterval)
    (entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) parameter)
    (items : List Item) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (items.map intervals)) :
    (edge.restrict start finish).doubledWinding =
      Winding.quarterPhase edge finish - Winding.quarterPhase edge start +
        4 * (items.map (fun item => (entries item).crossings)).foldl Int.add 0 := by
  have telescope : ∀ (items : List Item) (start finish : Rational),
      EndpointInterval.Chain start finish (items.map intervals) → ∀ initial : Int,
      4 * (items.map (fun item => (entries item).crossings)).foldl Int.add initial =
        (edge.restrict start finish).doubledWinding - Winding.quarterPhase edge finish +
          Winding.quarterPhase edge start + 4 * initial := by
    intro items
    induction items with
    | nil =>
      intro start finish chain initial
      cases chain
      have stationary := edge.doubledWinding_restrict_add start start start
      have zero : (edge.restrict start start).doubledWinding = 0 := by omega0
      change 4 * initial = (edge.restrict start start).doubledWinding -
        Winding.quarterPhase edge start + Winding.quarterPhase edge start + 4 * initial
      rewrite [zero]
      omega0
    | cons item remaining ih =>
      intro start finish chain initial
      change EndpointInterval.Chain start finish (intervals item :: remaining.map intervals) at chain
      generalize actual : intervals item = interval at chain
      cases interval with
      | mk first middle =>
        cases chain with
        | cons rest =>
          have current := (entries item).raw_eq
          change (edge.restrict (intervals item).start (intervals item).finish).doubledWinding =
            Winding.quarterPhase edge (intervals item).finish -
              Winding.quarterPhase edge (intervals item).start + 4 * (entries item).crossings at current
          have sameRaw := congrArg (fun interval : EndpointInterval =>
            (edge.restrict interval.start interval.finish).doubledWinding) actual
          have sameFirst := congrArg (fun interval : EndpointInterval =>
            Winding.quarterPhase edge interval.start) actual
          have sameLast := congrArg (fun interval : EndpointInterval =>
            Winding.quarterPhase edge interval.finish) actual
          change (edge.restrict (intervals item).start (intervals item).finish).doubledWinding =
            (edge.restrict start middle).doubledWinding at sameRaw
          change Winding.quarterPhase edge (intervals item).start = Winding.quarterPhase edge start at sameFirst
          change Winding.quarterPhase edge (intervals item).finish = Winding.quarterPhase edge middle at sameLast
          have later := ih middle finish rest (initial + (entries item).crossings)
          have combined := edge.doubledWinding_restrict_add start middle finish
          change 4 * (remaining.map (fun item => (entries item).crossings)).foldl Int.add
            (initial + (entries item).crossings) = _
          omega0
  have result := telescope items start finish chain 0
  omega0

/-- An independently retained whole comparison has exactly the ordered mixed crossing count.

The original restriction-addition law combines the actual signed entries;
the independent whole comparison retains its own raw reading and endpoint
phases. The equality does not follow from endpoint directions alone.
-/
theorem restrictions_crossings {edge : PolynomialEdge} (whole : Winding.Comparison edge parameter)
    (intervals : Item → EndpointInterval)
    (entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) parameter)
    (items : List Item) (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals)) :
    (items.map (fun item => (entries item).crossings)).foldl Int.add 0 = whole.traversal.crossings := by
  have combined := restrictions_raw edge intervals entries items edge.start edge.stop chain
  have retained : edge.restrict edge.start edge.stop = edge := by cases edge; rfl
  rewrite [retained] at combined
  have actual := whole.raw_eq
  omega0

/-- The actual saved mixed branch winding adds the whole comparison's signed count.

The retained sequential transports carry genuine normalized endpoint
meetings; the scalar chain binds the entries to the original restrictions.
-/
theorem Sequential.final_winding_restrictions {edge : PolynomialEdge}
    (whole : Winding.Comparison edge parameter) (intervals : Item → EndpointInterval)
    (entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) parameter)
    {items : List Item} {initial : Lifted parameter} (branches : Sequential entries items initial)
    (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals)) :
    branches.final.winding = initial.winding + whole.traversal.crossings := by
  have reading := branches.final_winding
  have count := restrictions_crossings whole intervals entries items chain
  have shifted := Purelib.Data.List.Fold.int_foldl_add
    (items.map (fun item => (entries item).crossings)) initial.winding
  have zero := Purelib.Data.List.Fold.int_foldl_add
    (items.map (fun item => (entries item).crossings)) 0
  omega0

/-- The actual restriction directions connect the independent whole comparison's endpoints. -/
theorem restrictions_whole_endpoints {edge : PolynomialEdge} (whole : Winding.Comparison edge parameter)
    (intervals : Item → EndpointInterval)
    (entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) parameter)
    (items : List Item) (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals)) :
    PathEndpoints (fun item => (entries item).initial) (fun item => (entries item).terminal)
      items whole.traversal.initial.direction whole.traversal.terminal.direction :=
  restrictions_endpoints edge intervals entries items edge.start edge.stop chain _ _
    (Entry.initial_value (.forward whole)) (Entry.terminal_value (.forward whole))

/-- Prepare a sequential branch once from the retained restrictions and whole initial direction. -/
@[expose] def Sequential.ofRestrictions {edge : PolynomialEdge} (whole : Winding.Comparison edge parameter)
    (intervals : Item → EndpointInterval)
    (entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) parameter)
    (items : List Item) (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals))
    (initial : Lifted parameter) (meeting : initial.direction = whole.traversal.initial.direction) :
    Sequential entries items initial :=
  Sequential.prepare entries items initial
    ((restrictions_whole_endpoints whole intervals entries items chain).castStart meeting.symm)

/-- Sequential restrictions and the independent whole branch have the same complete final lift.

The direction comes from the actual endpoint chain and the winding from the
ordered signed crossing fold and the whole comparison's independent reading.
-/
theorem Sequential.ofRestrictions_final {edge : PolynomialEdge} (whole : Winding.Comparison edge parameter)
    (intervals : Item → EndpointInterval)
    (entries : ∀ item, Entry (edge.restrict (intervals item).start (intervals item).finish) parameter)
    (items : List Item) (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals))
    (initial : Lifted parameter) (meeting : initial.direction = whole.traversal.initial.direction) :
    (Sequential.ofRestrictions whole intervals entries items chain initial meeting).final =
      (Path.Branch.ofComparison whole initial meeting).final := by
  apply Lifted.ext
  · exact ((Sequential.ofRestrictions whole intervals entries items chain initial meeting).terminal_eq
      ((restrictions_whole_endpoints whole intervals entries items chain).castStart meeting.symm)).trans
      (Lifted.Branch.terminal_eq _).symm
  · exact (Sequential.final_winding_restrictions whole intervals entries
      (Sequential.ofRestrictions whole intervals entries items chain initial meeting) chain).trans
      (Lifted.Branch.winding_eq _).symm

end Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed
