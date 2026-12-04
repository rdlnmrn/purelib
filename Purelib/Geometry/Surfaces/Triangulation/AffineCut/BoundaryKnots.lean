module

public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Data.Fin.Check
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Sort.RationalKey.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Shared exact boundary knots of spatial polygons -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut.BoundaryKnots

open Purelib.Data
open Purelib.Data.Fin (Check)
open Purelib.Data.List.FilterMap (mem_filterMap)
open Purelib.Data.List.Map (mem_map mem_map_of_mem)
open Purelib.Data.List.Membership (mem_append mem_cons mem_singleton)
open Purelib.Data.List.Sort
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

universe u
variable {Payload : Type u}

set_option genInjectivity false in
/-- A supplied original corner with its cached exact spatial position. -/
public structure Corner (Payload : Type u) where
  /-- The original occurrence or geometry retained by the consumer. -/
  original : Payload
  /-- The actual cached physical point. -/
  position : Vector3 Rational

set_option genInjectivity false in
/-- One supplied original corner, located at its checked closed clock on a directed segment. -/
public structure Knot (first last : Corner Payload) where
  /-- The exact original occurrence retained for this clock. -/
  corner : Corner Payload
  /-- The rational clock measured in the original segment direction. -/
  clock : Rational
  /-- The closed clock is at or after the original first endpoint. -/
  lower : 0 ≤ clock
  /-- The closed clock is at or before the original last endpoint. -/
  upper : clock ≤ 1
  /-- Evaluating the actual segment at this clock reads the retained physical point. -/
  read : segmentPoint first.position last.position clock = corner.position

/-- One coordinate of a displayed spatial point. -/
private def coordinate (axis : Fin 3) : Vector3 Rational → Rational :=
  Fin.cases Vector3.t (Fin.cases Vector3.r (fun _ => Vector3.s)) axis

/-- Select the first coordinate differing at the original endpoints. -/
private def differingAxis (first last : Corner Payload) (different : first.position ≠ last.position) :
    {axis : Fin 3 // coordinate axis first.position ≠ coordinate axis last.position} :=
  if t : first.position.t = last.position.t then
    if r : first.position.r = last.position.r then
      ⟨2, fun s => different (Vector3.ext t r s)⟩
    else ⟨1, r⟩
  else ⟨0, t⟩

/-- A coordinate of an original spatial segment is the corresponding affine scalar combination. -/
private theorem coordinate_segment (axis : Fin 3) (first last : Vector3 Rational) (clock : Rational) :
    coordinate axis (segmentPoint first last clock) =
      (1 - clock) * coordinate axis first + clock * coordinate axis last := by
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun _ => ?_) rest) axis <;> rfl

/-- A scalar convex reading lies in the closed range of its endpoints. -/
private theorem scalar_in_range (first last clock : Rational) (lower : 0 ≤ clock) (upper : clock ≤ 1) :
    min first last ≤ (1 - clock) * first + clock * last ∧
      (1 - clock) * first + clock * last ≤ max first last := by
  have other := Arithmetic.sub_nonneg_direct upper
  constructor
  · calc
      _ = (1 - clock) * min first last + clock * min first last := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) other)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) lower)
  · calc
      _ ≤ (1 - clock) * max first last + clock * max first last := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left _ _) other)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _) lower)
      _ = _ := by ring1

/-- Test the cheap coordinate window before computing a clock and rebuilding a physical point.

The window and reciprocal are the same cached data for every supplied
corner of the positional bank. An accepted clock also checks all three
original spatial coordinates.
-/
private def scan (first last : Corner Payload)
    (axis : {axis : Fin 3 // coordinate axis first.position ≠ coordinate axis last.position}) :
    Corner Payload → Option (Knot first last) :=
  let start := coordinate axis.val first.position
  let finish := coordinate axis.val last.position
  let low := min start finish
  let high := max start finish
  let reciprocal := (finish - start)⁻¹
  fun corner =>
    let value := coordinate axis.val corner.position
    if low ≤ value ∧ value ≤ high then
      let clock := (value - start) * reciprocal
      if accepted : (0 ≤ clock ∧ clock ≤ 1) ∧
          segmentPoint first.position last.position clock = corner.position then
        some ⟨corner, clock, accepted.1.1, accepted.1.2, accepted.2⟩
      else none
    else none

/-- The coordinate prefilter and recovered clock accept every supplied corner on the closed segment. -/
private theorem scan_accepts {first last corner : Corner Payload}
    (axis : {axis : Fin 3 // coordinate axis first.position ≠ coordinate axis last.position})
    (clock : Rational) (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (onEdge : segmentPoint first.position last.position clock = corner.position) :
    ∃ knot : Knot first last, scan first last axis corner = some knot ∧ knot.clock = clock := by
  let a := coordinate axis.val first.position
  let b := coordinate axis.val last.position
  let c := coordinate axis.val corner.position
  have atClock : c = (1 - clock) * a + clock * b :=
    (congrArg (coordinate axis.val) onEdge).symm.trans (coordinate_segment _ _ _ _)
  have bounds := scalar_in_range a b clock lower upper
  rw [← atClock] at bounds
  have computed : (c - a) * (b - a)⁻¹ = clock := by
    have difference : c - a = clock * (b - a) := by rw [atClock]; ring1
    rw [difference]
    calc
      _ = clock * ((b - a) * (b - a)⁻¹) := by ring1
      _ = _ := by rw [Fraction.Field.mul_inv_cancel (b - a) (rise_ne axis.property), mul_one]
  have accepted : (0 ≤ (c - a) * (b - a)⁻¹ ∧ (c - a) * (b - a)⁻¹ ≤ 1) ∧
      segmentPoint first.position last.position ((c - a) * (b - a)⁻¹) = corner.position := by
    rw [computed]
    exact ⟨⟨lower, upper⟩, onEdge⟩
  refine ⟨⟨corner, _, accepted.1.1, accepted.1.2, accepted.2⟩, ?_, computed⟩
  unfold scan
  rw [ite_eq_left bounds, dite_eq_left accepted]

/-- An inspected clock retains exactly the supplied original corner. -/
private theorem scan_corner {first last corner : Corner Payload}
    (axis : {axis : Fin 3 // coordinate axis first.position ≠ coordinate axis last.position})
    {knot : Knot first last} (found : scan first last axis corner = some knot) :
    knot.corner = corner := by
  unfold scan at found
  dsimp only at found
  split at found
  · split at found
    · exact (congrArg Knot.corner (Option.some.inj found)).symm
    · cases found
  · cases found

/-- The original first endpoint is always kept at clock zero. -/
private def firstKnot (first last : Corner Payload) : Knot first last :=
  ⟨first, 0, by decide +kernel, by decide +kernel, segmentPoint_start _ _⟩

/-- The original last endpoint is always kept at clock one. -/
private def lastKnot (first last : Corner Payload) : Knot first last :=
  ⟨last, 1, by decide +kernel, by decide +kernel, segmentPoint_finish _ _⟩

set_option genInjectivity false in
/-- The exact ordered knots of one original directed polygon side.

Every original bank point on the segment contributes its exact clock.
Equal physical knots keep just one clock, with the original side's own
endpoints taking priority over other occurrences at clocks zero and one.
-/
public structure Edge (bank : List (Corner Payload)) (first last : Corner Payload) where
  /-- The two original physical endpoints are distinct. -/
  different : first.position ≠ last.position
  /-- The retained original supplied knots, in side-clock order. -/
  knots : List (Knot first last)
  /-- The emitted knot clocks are strictly increasing. -/
  ordered : knots.Pairwise (fun earlier later => earlier.clock < later.clock)
  /-- Every knot retains an original bank corner or its own original endpoint. -/
  original : ∀ knot ∈ knots, knot.corner ∈ bank ∨ knot.corner = first ∨ knot.corner = last
  /-- Both original endpoint clocks are retained. -/
  endpoints : (0 : Rational) ∈ knots.map Knot.clock ∧ (1 : Rational) ∈ knots.map Knot.clock
  /-- Every supplied point on the same closed segment contributes its exact clock. -/
  complete : ∀ corner ∈ bank, ∀ clock, 0 ≤ clock → clock ≤ 1 →
    segmentPoint first.position last.position clock = corner.position → clock ∈ knots.map Knot.clock

/-- Refine one actual physical side using every original corner in the supplied bank. -/
public def Edge.refine (bank : List (Corner Payload)) (first last : Corner Payload)
    (different : first.position ≠ last.position) : Edge bank first last := by
  let axis := differingAxis first last different
  let candidates := bank.filterMap (scan first last axis) ++ [firstKnot first last, lastKnot first last]
  let knots := RationalKey.Basic.sort Knot.clock candidates
  refine ⟨different, knots, RationalKey.Basic.pairwise_sort _ _, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro knot member
    have chosen : knot ∈ candidates := RationalKey.Basic.mem_sort Knot.clock member
    rcases mem_append.mp chosen with sampled | atEndpoint
    · obtain ⟨corner, original, read⟩ := mem_filterMap.mp sampled
      exact Or.inl (scan_corner axis read ▸ original)
    · rcases mem_cons.mp atEndpoint with atFirst | atLast
      · exact Or.inr (Or.inl (congrArg Knot.corner atFirst))
      · exact Or.inr (Or.inr (congrArg Knot.corner (mem_singleton.mp atLast)))
  · apply (RationalKey.Basic.keys_sort _ _ _).mpr
    exact mem_map_of_mem (f := Knot.clock) (mem_append.mpr (.inr (List.Mem.head _)))
  · apply (RationalKey.Basic.keys_sort _ _ _).mpr
    exact mem_map_of_mem (f := Knot.clock) (mem_append.mpr (.inr (List.Mem.tail _ (List.Mem.head _))))
  · intro corner member clock lower upper onEdge
    obtain ⟨knot, accepted, known⟩ := scan_accepts axis clock lower upper onEdge
    have inCandidates : knot ∈ candidates :=
      mem_append.mpr (.inl (mem_filterMap.mpr ⟨corner, member, accepted⟩))
    exact (RationalKey.Basic.keys_sort _ _ _).mpr (known ▸ mem_map_of_mem (f := Knot.clock) inCandidates)

/-- Every supplied corner on a side has a retained knot at its exact position. -/
public theorem Edge.covers {bank : List (Corner Payload)} {first last : Corner Payload}
    (edge : Edge bank first last) (corner : Corner Payload) (member : corner ∈ bank)
    (clock : Rational) (lower : 0 ≤ clock) (upper : clock ≤ 1)
    (onEdge : segmentPoint first.position last.position clock = corner.position) :
    ∃ knot ∈ edge.knots, knot.clock = clock ∧ knot.corner.position = corner.position := by
  have known := edge.complete corner member clock lower upper onEdge
  obtain ⟨knot, retained, same⟩ := mem_map.mp known
  exact ⟨knot, retained, same, knot.read.symm.trans ((congrArg (segmentPoint first.position last.position)
    same).trans onEdge)⟩

/-- The original ordered consecutive sides, including the final closing side. -/
private def closeSides (start current : Corner Payload) : List (Corner Payload) →
    List (Corner Payload × Corner Payload)
  | [] => [(current, start)]
  | next :: rest => (current, next) :: closeSides start next rest

/-- Read the original boundary sides in directed cyclic order. -/
public def sides : List (Corner Payload) → List (Corner Payload × Corner Payload)
  | [] => []
  | first :: rest => closeSides first first rest

set_option genInjectivity false in
/-- A contour retains the actual original side bank and all corresponding ordered edge refinements. -/
public structure Contour (bank boundary : List (Corner Payload)) where
  /-- The original contour contains at least three corners. -/
  enough : 3 ≤ boundary.length
  /-- The actual materialized cyclic sides of the original contour. -/
  edges : {value : List (Corner Payload × Corner Payload) // value = sides boundary}
  /-- Each ordered original side retains its exact shared knots. -/
  refined : DependentVector fun side : Fin edges.val.length =>
    Edge bank (edges.val.get side).1 (edges.val.get side).2

set_option genInjectivity false in
/-- The exact outcome of refining a supplied contour against its shared corner bank. -/
public inductive Outcome (bank boundary : List (Corner Payload)) where
  /-- The supplied boundary has fewer than three original corners. -/
  | short (missing : ¬ 3 ≤ boundary.length)
  /-- An actual directed boundary side has coincident physical endpoints. -/
  | stationary (side : Fin (sides boundary).length)
      (equal : ((sides boundary).get side).1.position = ((sides boundary).get side).2.position)
  /-- All actual directed sides retain their shared closed knots. -/
  | refined (contour : Contour bank boundary)

/-- Refine every original side once against the same shared corner bank. -/
public def refine (bank boundary : List (Corner Payload)) : Outcome bank boundary := by
  if enough : 3 ≤ boundary.length then
    let edges := sides boundary
    match Check.check fun side : Fin edges.length => (edges.get side).1.position ≠ (edges.get side).2.position with
    | .valid proper =>
      exact .refined ⟨enough, ⟨edges, rfl⟩, DependentVector.ofFn fun side =>
        Edge.refine bank (edges.get side).1 (edges.get side).2 (proper side)⟩
    | .invalid side failed =>
      if equal : (edges.get side).1.position = (edges.get side).2.position then
        exact .stationary side equal
      else exact (failed equal).elim
  else exact .short enough

namespace Contour

variable {bank boundary : List (Corner Payload)}

/-- The exact rational mean of the original boundary corners, before inserting knots. -/
public def center (_contour : Contour bank boundary) : Vector3 Rational :=
  let total := boundary.foldl (fun sum corner => sum.add corner.position) (⟨0, 0, 0⟩ : Vector3 Rational)
  total.scale (1 / (boundary.length : Rational))

set_option genInjectivity false in
/-- A fan triangle keeps the original directed side and its exact two elementary endpoint clocks. -/
public structure Triangle (contour : Contour bank boundary) where
  /-- The actual original side in the retained contour. -/
  side : Fin contour.edges.val.length
  /-- The first knot of the elementary directed side. -/
  first : Knot (contour.edges.val.get side).1 (contour.edges.val.get side).2
  /-- The next knot of the same elementary directed side. -/
  last : Knot (contour.edges.val.get side).1 (contour.edges.val.get side).2
  /-- The elementary directed side has positive clock width. -/
  increasing : first.clock < last.clock

/-- Emit one triangle for every consecutive knot pair on one original side. -/
private def alongSide (contour : Contour bank boundary) (side : Fin contour.edges.val.length) :
    (knots : List (Knot (contour.edges.val.get side).1 (contour.edges.val.get side).2)) →
    knots.Pairwise (fun earlier later => earlier.clock < later.clock) → List (Triangle contour)
  | first :: last :: rest, ordered =>
    let step := List.pairwise_cons.mp ordered
    ⟨side, first, last, step.1 last (List.Mem.head rest)⟩ :: alongSide contour side (last :: rest) step.2
  | _, _ => []

/-- Produce one center-fan triangle per retained elementary boundary segment.

The original contour and its center stay outside the triangle word. The
first and last knot of every emitted triangle retain their original
physical position and actual positive-width clock interval.
-/
public def fan (contour : Contour bank boundary) : List (Triangle contour) :=
  (List.ofFn fun side =>
    let edge := contour.refined.get side
    alongSide contour side edge.knots edge.ordered).flatten

end Contour
end Purelib.Geometry.Surfaces.Triangulation.AffineCut.BoundaryKnots
