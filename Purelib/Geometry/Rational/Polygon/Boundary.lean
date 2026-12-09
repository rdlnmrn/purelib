module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.List.Minimum
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic

public import Purelib.Geometry.Rational.Affine
public import Purelib.Data.Fin.Cyclic.Reversal
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Geometry.Rational.Affine.Segment
public import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Geometric intersections of retained cyclic boundaries

Every edge reads the same original finite coordinate function at its source
and cyclic successor. Embeddedness keeps both independent affine parameters
and identifies precisely the original cyclic endpoint meetings.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Boundary

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Data.Gaussian
open Purelib.Data.List.OfFn.Basic (mem_ofFn ofFn_congr)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)

variable {count : Nat}

/-- Read one original directed boundary edge at its original rational parameter. -/
@[expose] def point (positive : 0 < count) (coordinates : Fin count → Canonical)
    (edge : Fin count) (time : Fraction.Rational) : Canonical :=
  line (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge) - coordinates edge) time

/-- The original zero parameter reads the same retained source vertex. -/
theorem point_zero (positive : 0 < count) (coordinates : Fin count → Canonical) (edge : Fin count) :
    point positive coordinates edge 0 = coordinates edge := line_zero _ _

/-- The original unit parameter reads the same retained cyclic target vertex. -/
theorem point_one (positive : 0 < count) (coordinates : Fin count → Canonical) (edge : Fin count) :
    point positive coordinates edge 1 = coordinates (Successor.cyclicSuccessor positive edge) := line_one _ _

/-- Original edge and parameter identities for a meeting on a cyclic boundary. -/
abbrev Contact (positive : 0 < count) (first last : Fin count) (firstTime lastTime : Fraction.Rational) : Prop :=
  (first = last ∧ firstTime = lastTime) ∨
    (Successor.cyclicSuccessor positive first = last ∧ firstTime = 1 ∧ lastTime = 0) ∨
      (Successor.cyclicSuccessor positive last = first ∧ firstTime = 0 ∧ lastTime = 1)

namespace Contact

/-- Reversing both original observations preserves their same cyclic meeting identities. -/
theorem symm {positive : 0 < count} {first last : Fin count} {firstTime lastTime : Fraction.Rational}
    (contact : Contact positive first last firstTime lastTime) : Contact positive last first lastTime firstTime := by
  rcases contact with same | next | previous
  · exact .inl ⟨same.1.symm, same.2.symm⟩
  · exact .inr (.inr ⟨next.1, next.2.2, next.2.1⟩)
  · exact .inr (.inl ⟨previous.1, previous.2.2, previous.2.1⟩)

end Contact

/-- The prescribed original cyclic contacts always give equal boundary readings. -/
theorem point_eq_of_contact (positive : 0 < count) (coordinates : Fin count → Canonical)
    {first last : Fin count} {firstTime lastTime : Fraction.Rational}
    (contact : Contact positive first last firstTime lastTime) :
    point positive coordinates first firstTime = point positive coordinates last lastTime := by
  rcases contact with ⟨same, times⟩ | ⟨next, firstOne, lastZero⟩ | ⟨previous, firstZero, lastOne⟩
  · rewrite [same, times]
    rfl
  · rewrite [firstOne, lastZero, point_one, point_zero]
    exact congrArg coordinates next
  · rewrite [firstZero, lastOne, point_zero, point_one]
    exact (congrArg coordinates previous).symm

/-- Independent closed boundary readings meet exactly on their original edge or cyclic endpoints. -/
@[expose] def Embedded (positive : 0 < count) (coordinates : Fin count → Canonical) : Prop :=
  ∀ (first last : Fin count) (firstTime lastTime : Fraction.Rational),
    (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
      (point positive coordinates first firstTime = point positive coordinates last lastTime ↔
        Contact positive first last firstTime lastTime)

/-- Reversing the same original cycle reverses its edge parameter without changing the affine point. -/
theorem point_reversed (positive : 0 < count) (coordinates : Fin count → Canonical)
    (edge : Fin count) (time : Fraction.Rational) :
    point positive (fun index => coordinates (Reversal.index positive index)) edge time =
      point positive coordinates (Reversal.index positive (Successor.cyclicSuccessor positive edge)) (1 - time) := by
  unfold point
  dsimp only
  rewrite [Reversal.successor_index_successor]
  exact (Segment.line_reverse _ _ time).symm

/-- Complementing the same original unit parameter stays in the closed unit interval. -/
private theorem complement_unit {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
  ⟨Fraction.Order.Arithmetic.sub_nonneg_direct unit.2,
    (Fraction.Order.Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩

/-- Equal complemented original parameters recover their same scalar values. -/
private theorem complement_injective {first last : Fraction.Rational} (same : 1 - first = 1 - last) : first = last := by
  calc
    first = 1 - (1 - first) := by ring1
    _ = 1 - (1 - last) := congrArg (fun value => 1 - value) same
    _ = last := by ring1

namespace Embedded

/-- Distinct original boundary edges have no meeting at a strictly interior parameter of the first edge. -/
theorem no_interior_meeting {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (first last : Fin count) (different : first ≠ last)
    {firstTime lastTime : Fraction.Rational} (firstInterior : 0 < firstTime ∧ firstTime < 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    point positive coordinates first firstTime ≠ point positive coordinates last lastTime := by
  intro same
  rcases (embedded first last firstTime lastTime ⟨firstInterior.1.1, firstInterior.2.1⟩ lastUnit).mp same with
    sameEdge | nextEdge | previousEdge
  · exact different sameEdge.1
  · rewrite [nextEdge.2.1] at firstInterior
    exact firstInterior.2.2 (Fraction.Order.Basic.le_refl _)
  · rewrite [previousEdge.2.1] at firstInterior
    exact firstInterior.1.2 (Fraction.Order.Basic.le_refl _)

/-- A closed boundary reading is an original vertex exactly at its source or target parameter. -/
theorem vertex_meeting {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (edge vertex : Fin count) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    point positive coordinates edge time = coordinates vertex ↔
      (edge = vertex ∧ time = 0) ∨ (Successor.cyclicSuccessor positive edge = vertex ∧ time = 1) := by
  constructor
  · intro same
    have contact := (embedded edge vertex time 0 unit (by decide)).mp
      (same.trans (point_zero positive coordinates vertex).symm)
    rcases contact with sameEdge | nextEdge | previousEdge
    · exact .inl sameEdge
    · exact .inr ⟨nextEdge.1, nextEdge.2.1⟩
    · exact False.elim ((by decide : (0 : Fraction.Rational) ≠ 1) previousEdge.2.2)
  · intro contact
    rcases contact with ⟨sameEdge, zero⟩ | ⟨nextEdge, one⟩
    · exact (congrArg (point positive coordinates edge) zero).trans
        ((point_zero positive coordinates edge).trans (congrArg coordinates sameEdge))
    · exact (congrArg (point positive coordinates edge) one).trans
        ((point_one positive coordinates edge).trans (congrArg coordinates nextEdge))

/-- The same retained coordinate function is injective on all original cyclic vertex occurrences. -/
theorem vertex_injective {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) : Function.Injective coordinates := by
  intro first last same
  have contact := (embedded.vertex_meeting first last (time := 0) (by decide)).mp
    ((point_zero positive coordinates first).trans same)
  rcases contact with sameVertex | nextVertex
  · exact sameVertex.1
  · exact False.elim ((by decide : (0 : Fraction.Rational) ≠ 1) nextVertex.2)

/-- An exact count transport retains the same original coordinates and independent-parameter intersection law. -/
theorem cast {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) {target : Nat} (same : count = target) (targetPositive : 0 < target) :
    Embedded targetPositive (fun index => coordinates (Fin.cast same.symm index)) := by
  cases same
  exact embedded

/-- Anchored reversal preserves the complete original boundary embedding, with both parameters complemented.

Every new edge is its original reversed edge. The original cyclic
successor identifications become predecessor identifications, while the
same original index involution and scalar complement recover both labels
and both parameters without changing the coordinate owner.
-/
theorem reversed {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) :
    Embedded positive (fun index => coordinates (Reversal.index positive index)) := by
  intro first last firstTime lastTime firstUnit lastUnit
  constructor
  · intro same
    have original := (point_reversed positive coordinates first firstTime).symm.trans
      (same.trans (point_reversed positive coordinates last lastTime))
    rcases (embedded _ _ (1 - firstTime) (1 - lastTime)
      (complement_unit firstUnit) (complement_unit lastUnit)).mp original with sameEdge | nextEdge | previousEdge
    · have successors := Reversal.index_injective positive sameEdge.1
      have indices := congrArg (Predecessor.cyclicPredecessor positive) successors
      rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at indices
      exact .inl ⟨indices, complement_injective sameEdge.2⟩
    · have next := nextEdge.1
      rewrite [Reversal.successor_index_successor] at next
      have indices := Reversal.index_injective positive next
      have firstZero : firstTime = 0 := complement_injective (nextEdge.2.1.trans (by ring1))
      have lastOne : lastTime = 1 := complement_injective (nextEdge.2.2.trans (by ring1))
      exact .inr (.inr ⟨indices.symm, firstZero, lastOne⟩)
    · have previous := previousEdge.1
      rewrite [Reversal.successor_index_successor] at previous
      have indices := Reversal.index_injective positive previous
      have firstOne : firstTime = 1 := complement_injective (previousEdge.2.1.trans (by ring1))
      have lastZero : lastTime = 0 := complement_injective (previousEdge.2.2.trans (by ring1))
      exact .inr (.inl ⟨indices.symm, firstOne, lastZero⟩)
  · exact point_eq_of_contact positive (fun index => coordinates (Reversal.index positive index))

end Embedded

/-- A positive rational squared-distance floor from a query to selected original cyclic boundary edges.

Every retained bounded edge keeps its original coordinates and independent
unit parameter. The default selection retains the complete boundary.
A restricted selection can omit an edge containing the query without
claiming apartness from that omitted edge.
-/
abbrev Clearance (positive : 0 < count) (coordinates : Fin count → Canonical) (center : Canonical)
    (active : Fin count → Bool := fun _ => true) :=
  {bound : Fraction.Rational // 0 < bound ∧ ∀ (edge : Fin count) (time : Fraction.Rational),
    (0 ≤ time ∧ time ≤ 1) → active edge = true →
      bound ≤ Norm.Basic.normSq (point positive coordinates edge time - center)}

/-- Compute one common floor for the selected original bounded edges, retaining unit fillers for omitted entries.

Only selected entries invoke the original point-separation constructor.
One ordered finite bound table and its minimum supply the certificate.
The same branch logic serves complete boundaries and punctured edge banks.
-/
private def clearanceSelected (positive : 0 < count) (coordinates : Fin count → Canonical) (center : Canonical)
    (active : Fin count → Bool)
    (apart : ∀ edge : Fin count, active edge = true → ∀ time : Fraction.Rational,
      (0 ≤ time ∧ time ≤ 1) → point positive coordinates edge time ≠ center) :
    Clearance positive coordinates center active := by
  let floor := fun edge : Fin count => if kept : active edge = true then
    (Segment.separationFromPoint (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
      center (apart edge kept)).val else 1
  let bounds := List.ofFn floor
  have positiveBounds : ∀ value ∈ bounds, 0 < value := by
    intro value member
    obtain ⟨edge, same⟩ := mem_ofFn.mp member
    have positiveFloor : 0 < floor edge := by
      dsimp only [floor]
      split
      · rename_i kept
        exact (Segment.separationFromPoint (coordinates edge)
          (coordinates (Successor.cyclicSuccessor positive edge)) center (apart edge kept)).property.1
      · decide
    exact positiveFloor.trans_eq same
  refine ⟨positiveMinimum bounds, positiveMinimum_pos bounds positiveBounds, ?_⟩
  intro edge time unit kept
  have retained : floor edge ∈ bounds := mem_ofFn.mpr ⟨edge, rfl⟩
  have common := positiveMinimum_le_of_mem retained
  dsimp only [floor] at common
  rewrite [dite_eq_left kept] at common
  have lower := (Segment.separationFromPoint (coordinates edge)
    (coordinates (Successor.cyclicSuccessor positive edge)) center (apart edge kept)).property.2 time 0 unit (by decide)
  rewrite [line_zero] at lower
  exact common.trans lower

/-- Compute a positive uniform point clearance from every original bounded edge of the same cyclic boundary.

Each edge computes its original point-separation bound once. The finite
minimum retains that exact ordered bound table and gives one common floor.
Only actual apartness from the boundary is required; no numerical lower
bound, embedding, nonstationary-edge evidence or search budget is supplied.
-/
def clearance (positive : 0 < count) (coordinates : Fin count → Canonical) (center : Canonical)
    (apart : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point positive coordinates edge time ≠ center) :
    Clearance positive coordinates center :=
  clearanceSelected positive coordinates center (fun _ => true) (fun edge _kept => apart edge)

/-- The complete-boundary constructor retains the exact original finite minimum of its point-separation floors.

The complete selection omits no edge. Its scalar result is therefore the
same ordered original table, including stationary edges, rather than a
new numerical bound or a replay of the separation procedure.
-/
theorem clearance_eq_minimum (positive : 0 < count) (coordinates : Fin count → Canonical) (center : Canonical)
    (apart : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point positive coordinates edge time ≠ center) :
    (clearance positive coordinates center apart).val = positiveMinimum
      (List.ofFn fun edge : Fin count => (Segment.separationFromPoint (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge)) center (apart edge)).val) := by
  unfold clearance clearanceSelected
  apply congrArg positiveMinimum
  apply ofFn_congr
  intro edge
  rfl

/-- A singleton cyclic boundary retains the minimum of its exact point quadrance and the initial unit bound.

The sole edge is stationary. This scalar readback identifies the computed
floor without exposing either executable constructor implementation.
-/
theorem clearance_singleton (point center : Canonical)
    (apart : ∀ (edge : Fin 1) (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
      Boundary.point (by decide) (fun _ => point) edge time ≠ center) :
    (clearance (by decide) (fun _ : Fin 1 => point) center apart).val =
      min (Norm.Basic.normSq (point - center)) 1 := by
  rewrite [clearance_eq_minimum]
  change min (Segment.separationFromPoint point point center (apart 0)).val 1 = _
  exact congrArg (fun floor : Fraction.Rational => min floor 1)
    (Segment.separationFromPoint_self point center (apart 0))

namespace Clearance

/-- Construct corner queries using the exact retained nonincident vertex floor and common direction.

The existing collar constructor consumes the floor and direction as value
arguments. Its original three endpoints are the same predecessor, vertex
and successor of the supplied bounded coordinate function.
-/
def cornerQueries {positive : 0 < count} {coordinates : Fin count → Canonical} {vertex : Fin count}
    (prepared : Clearance positive coordinates (coordinates vertex)
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor positive edge ≠ vertex)))
    (direction : Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
      (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex))) :
    Collar.CornerQueries (coordinates (Predecessor.cyclicPredecessor positive vertex))
      (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)) prepared.val :=
  Collar.cornerQueries direction prepared.val prepared.property.1

/-- The retained vertex query pair reads the same original center, direction and numerical floor once.

Both offsets share the single width request. The readback does not unfold
the quantified clearance certificate or recompute its finite bound table.
-/
theorem cornerQueries_read {positive : 0 < count} {coordinates : Fin count → Canonical} {vertex : Fin count}
    (prepared : Clearance positive coordinates (coordinates vertex)
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor positive edge ≠ vertex)))
    (direction : Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
      (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex))) :
    let width := Collar.displacementRequest direction.val prepared.val
    (prepared.cornerQueries direction).val =
      (Collar.point (coordinates vertex) direction.val width,
        Collar.point (coordinates vertex) (-direction.val) width) :=
  Collar.cornerQueries_read direction prepared.val prepared.property.1

/-- Two query endpoints inside a retained clearance ball give a chord disjoint from each selected original edge.

Convexity of the translated endpoint quadrances pays the same bound at
every unit point of the query chord. Both independent edge parameters and
the original edge selection remain explicit, including stationary edges.
-/
theorem disjoint_chord {positive : 0 < count} {coordinates : Fin count → Canonical} {center : Canonical}
    {active : Fin count → Bool} (prepared : Clearance positive coordinates center active)
    (first last : Canonical)
    (firstClose : Norm.Basic.normSq (first - center) < prepared.val)
    (lastClose : Norm.Basic.normSq (last - center) < prepared.val)
    (edge : Fin count) (kept : active edge = true) (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    point positive coordinates edge sourceTime ≠ line first (last - first) queryTime := by
  intro same
  have lower := prepared.property.2 edge sourceTime sourceUnit kept
  rewrite [same] at lower
  have upper := Segment.normSq_line_lt_of_endpoint_bounds (first - center) (last - center)
    firstClose lastClose queryUnit
  have shifted : line (first - center) ((last - center) - (first - center)) queryTime =
      line first (last - first) queryTime - center := by
    unfold line
    ring1
  rewrite [shifted] at upper
  exact upper.not_ge lower

/-- A query segment inside the retained clearance ball misses every original closed boundary edge.

The squared distance from the original query to any unit point of its
movement segment is bounded by the same endpoint displacement. The
computed boundary floor therefore excludes a meeting for both independent
unit parameters, including stationary source and query segments.
-/
theorem disjoint_segment {positive : 0 < count} {coordinates : Fin count → Canonical} {first : Canonical}
    (prepared : Clearance positive coordinates first) (last : Canonical)
    (close : Norm.Basic.normSq (last - first) < prepared.val) (edge : Fin count)
    (sourceTime queryTime : Fraction.Rational) (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1)
    (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    point positive coordinates edge sourceTime ≠ line first (last - first) queryTime := by
  intro same
  have lower := prepared.property.2 edge sourceTime sourceUnit rfl
  rewrite [same] at lower
  have upper := ((Norm.Bounds.normSq_sub_symm _ _).trans_le
    (Segment.normSq_source_sub_line_le first last queryUnit)).trans_eq (Norm.Bounds.normSq_sub_symm _ _)
  exact close.not_ge (lower.trans upper)

end Clearance

/-- The original segment crossing queries viewed through one retained boundary edge and its selected-edge floor.

This exact type view keeps the same segment query pair, selected point,
orientation and distance payments. The original bounded edge, coordinate
function and retained clearance determine its source endpoints and bound;
no query data or correctness fields are copied.
-/
abbrev CrossingQueries (positive : 0 < count) (coordinates : Fin count → Canonical) (selected : Fin count)
    (parameter : Fraction.Rational)
    (prepared : Clearance positive coordinates (point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected))) :=
  Segment.CrossingQueries (coordinates selected)
    (coordinates (Successor.cyclicSuccessor positive selected)) parameter prepared.val

namespace Embedded

/-- Every edge of the original embedded cycle has a nonzero original endpoint displacement.

A stationary edge would put its midpoint at its own source vertex.
The original vertex-contact law permits that reading only at the two
endpoint parameters, excluding the midpoint without a count assumption.
-/
theorem edge_nonzero {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (edge : Fin count) :
    coordinates (Successor.cyclicSuccessor positive edge) - coordinates edge ≠ 0 := by
  intro zero
  have fixed : point positive coordinates edge (1 / 2) = coordinates edge := by
    unfold point
    rewrite [zero]
    unfold line
    ring1
  rcases (embedded.vertex_meeting edge edge (by decide)).mp fixed with atSource | atTarget
  · exact (by decide : (1 / 2 : Fraction.Rational) ≠ 0) atSource.2
  · exact (by decide : (1 / 2 : Fraction.Rational) ≠ 1) atTarget.2

/-- Successive original edges meet only at their shared target and source parameters.

The original embedding excludes equal adjacent labels and a reversed
two-edge cycle by their strict interior intersection. No lower bound on
the number of vertices or separate corner certificate is supplied.
-/
theorem adjacent_meeting {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (edge : Fin count)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : point positive coordinates edge firstTime =
      point positive coordinates (Successor.cyclicSuccessor positive edge) lastTime) :
    firstTime = 1 ∧ lastTime = 0 := by
  let next := Successor.cyclicSuccessor positive edge
  have different : edge ≠ next := by
    intro equal
    apply embedded.edge_nonzero edge
    calc
      coordinates next - coordinates edge = coordinates edge - coordinates edge :=
        congrArg (fun value => value - coordinates edge) (congrArg coordinates equal.symm)
      _ = 0 := by ring1
  rcases (embedded edge next firstTime lastTime firstUnit lastUnit).mp same with sameEdge | nextEdge | previous
  · exact (different sameEdge.1).elim
  · exact nextEdge.2
  · have overlap : point positive coordinates edge (1 / 2) = point positive coordinates next (1 / 2) := by
      change line (coordinates edge) (coordinates next - coordinates edge) (1 / 2) =
        line (coordinates next) (coordinates (Successor.cyclicSuccessor positive next) - coordinates next) (1 / 2)
      rewrite [previous.1]
      have reversed := Segment.line_reverse (coordinates edge) (coordinates next) (1 / 2)
      rewrite [(by decide : (1 : Fraction.Rational) - 1 / 2 = 1 / 2)] at reversed
      exact reversed.symm
    exact (embedded.no_interior_meeting edge next different (by decide) (by decide) overlap).elim

/-- Compute a common forward direction at the same original bounded vertex.

The original predecessor and successor retain both incident displacements.
Their endpoint-only intersection supplies the existing segment direction
constructor, without copying coordinates or assuming a convex corner.
-/
def cornerDirection {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (vertex : Fin count) :
    Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
      (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)) := by
  apply Segment.forwardDirection
  intro firstTime lastTime firstUnit lastUnit same
  apply embedded.adjacent_meeting (Predecessor.cyclicPredecessor positive vertex) firstUnit lastUnit
  change line (coordinates (Predecessor.cyclicPredecessor positive vertex))
      (coordinates (Successor.cyclicSuccessor positive (Predecessor.cyclicPredecessor positive vertex)) -
        coordinates (Predecessor.cyclicPredecessor positive vertex)) firstTime =
    point positive coordinates (Successor.cyclicSuccessor positive
      (Predecessor.cyclicPredecessor positive vertex)) lastTime
  rewrite [Successor.successor_predecessor]
  exact same

/-- Store the original computed corner directions once in their indexed dependent vector.

Each entry keeps its original predecessor, vertex and successor. Later
width and query constructions read this same materialized bank instead of
replaying the direction constructor through an unmaterialized function.
-/
def cornerDirections {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) : DependentVector (fun vertex : Fin count =>
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex))) :=
  DependentVector.ofFn (fun vertex => embedded.cornerDirection vertex)

/-- Reading the stored direction bank recovers the original constructor at the same bounded vertex. -/
theorem cornerDirections_get {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (vertex : Fin count) :
    embedded.cornerDirections.get vertex = embedded.cornerDirection vertex := by
  unfold cornerDirections
  exact DependentVector.ofFn_get _ vertex

/-- Compute positive clearance from an original vertex to every nonincident original edge.

The two incident entries are omitted before separation. Original vertex
contacts give apartness for all remaining bounded edges, so the same finite
table and minimum retain the complete nonincident distance certificate.
-/
def vertexClearance {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (vertex : Fin count) :
    Clearance positive coordinates (coordinates vertex)
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor positive edge ≠ vertex)) := by
  apply clearanceSelected
  intro edge kept time unit same
  have nonincident := of_decide_eq_true kept
  rcases (embedded.vertex_meeting edge vertex unit).mp same with source | target
  · exact nonincident.1 source.1
  · exact nonincident.2 target.1

/-- Compute positive clearance at an interior parameter from every other original edge of the same embedded boundary.

The retained parameter lies strictly inside its selected edge. The original
independent-parameter embedding therefore supplies apartness from every
other edge. The selected entry is omitted before point separation, so
no false apartness from its own selected point is required or computed.
-/
def edgeClearance {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (selected : Fin count) (parameter : Fraction.Rational)
    (interior : 0 < parameter ∧ parameter < 1) :
    Clearance positive coordinates (point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected)) := by
  apply clearanceSelected
  intro edge kept queryTime unit same
  have different : selected ≠ edge := Ne.symm (of_decide_eq_true kept)
  exact (embedded.no_interior_meeting selected edge different interior unit) same.symm

/-- Compute the original segment crossing pair from an embedded edge and its retained selected-edge clearance.

The same original embedding supplies the nonzero direction. The segment
constructor consumes the retained numerical allowance as a value, keeping
both actual query points and all scalar guarantees under their original
boundary edge and coordinate owner.
-/
def crossingQueries {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (selected : Fin count) (parameter : Fraction.Rational)
    (interior : 0 < parameter ∧ parameter < 1)
    (prepared : Clearance positive coordinates (point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected))) : CrossingQueries positive coordinates selected parameter prepared :=
  Segment.crossingQueries (coordinates selected) (coordinates (Successor.cyclicSuccessor positive selected))
    parameter prepared.val (embedded.edge_nonzero selected) interior prepared.property.1

/-- The computed crossing pair reads its original selected point and the same scaled normal on both sides.

The retained allowance and original displacement quadrance determine one
width. This complete-value readback exposes the two actual query values
without requiring reduction of the proof-bearing constructor.
-/
theorem crossingQueries_read {positive : 0 < count} {coordinates : Fin count → Canonical}
    (embedded : Embedded positive coordinates) (selected : Fin count) (parameter : Fraction.Rational)
    (interior : 0 < parameter ∧ parameter < 1)
    (prepared : Clearance positive coordinates (point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected))) :
    let direction := coordinates (Successor.cyclicSuccessor positive selected) - coordinates selected
    let width := prepared.val / (Norm.Basic.normSq direction + prepared.val + 1)
    let normal : Canonical := ⟨-direction.im, direction.re⟩
    let displacement := Cast.Path.ofCoordinate width * normal
    (embedded.crossingQueries selected parameter interior prepared).val =
      (point positive coordinates selected parameter - displacement,
        point positive coordinates selected parameter + displacement) := by
  exact Segment.crossingQueries_read (coordinates selected)
    (coordinates (Successor.cyclicSuccessor positive selected)) parameter prepared.val
    (embedded.edge_nonzero selected) interior prepared.property.1

end Embedded

/-- A retained scalar is a uniform squared-distance lower bound for all original nonneighboring closed edges.

The original bounded labels exclude equal and incident pairs. Both affine
parameters and their unit bounds remain independent, so this exact predicate
is a view of the pointwise laws of an existing nonneighbor-clearance cache.
-/
abbrev NonneighborBound (positive : 0 < count) (coordinates : Fin count → Canonical)
    (allowance : Fraction.Rational) : Prop :=
  ∀ first last : Fin count,
    (first ≠ last ∧ Successor.cyclicSuccessor positive first ≠ last ∧
      Successor.cyclicSuccessor positive last ≠ first) → ∀ firstTime lastTime : Fraction.Rational,
    (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
    allowance ≤ Norm.Basic.normSq (point positive coordinates first firstTime -
      point positive coordinates last lastTime)

namespace NonneighborBound

/-- Exact count transport preserves the same scalar floor on the same original bounded coordinates. -/
theorem cast {positive : 0 < count} {coordinates : Fin count → Canonical} {allowance : Fraction.Rational}
    (bounded : NonneighborBound positive coordinates allowance) {target : Nat} (same : count = target)
    (targetPositive : 0 < target) :
    NonneighborBound targetPositive (fun index => coordinates (Fin.cast same.symm index)) allowance := by
  cases same
  exact bounded

/-- Anchored reversal preserves the original nonneighbor floor and complements both independent parameters.

The reversed source edge is its same original edge in the opposite
direction. Reversal exchanges the two adjacency exclusions and preserves
distinct labels; every bound uses the unchanged scalar allowance.
-/
theorem reversed {positive : 0 < count} {coordinates : Fin count → Canonical} {allowance : Fraction.Rational}
    (bounded : NonneighborBound positive coordinates allowance) :
    NonneighborBound positive (fun index => coordinates (Reversal.index positive index)) allowance := by
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  have different : Reversal.index positive (Successor.cyclicSuccessor positive first) ≠
      Reversal.index positive (Successor.cyclicSuccessor positive last) := by
    intro same
    have indices := congrArg (Predecessor.cyclicPredecessor positive) (Reversal.index_injective positive same)
    rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at indices
    exact nonneighbors.1 indices
  have notNext : Successor.cyclicSuccessor positive
      (Reversal.index positive (Successor.cyclicSuccessor positive first)) ≠
        Reversal.index positive (Successor.cyclicSuccessor positive last) := by
    intro same
    rewrite [Reversal.successor_index_successor] at same
    exact nonneighbors.2.2 (Reversal.index_injective positive same).symm
  have notPrevious : Successor.cyclicSuccessor positive
      (Reversal.index positive (Successor.cyclicSuccessor positive last)) ≠
        Reversal.index positive (Successor.cyclicSuccessor positive first) := by
    intro same
    rewrite [Reversal.successor_index_successor] at same
    exact nonneighbors.2.1 (Reversal.index_injective positive same).symm
  have original := bounded _ _ ⟨different, notNext, notPrevious⟩ (1 - firstTime) (1 - lastTime)
    (complement_unit firstUnit) (complement_unit lastUnit)
  exact original.trans_eq (congrArg₂ (fun first last : Canonical => Norm.Basic.normSq (first - last))
    (point_reversed positive coordinates first firstTime) (point_reversed positive coordinates last lastTime)).symm

end NonneighborBound

/-- Original common corner directions give both positive projections along each retained cyclic edge. -/
theorem directions_forward {positive : 0 < count} {coordinates : Fin count → Canonical}
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex))) (edge : Fin count) :
    0 < Collar.projection (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
      (directions edge).val ∧
    0 < Collar.projection (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
      (directions (Successor.cyclicSuccessor positive edge)).val := by
  let next := Successor.cyclicSuccessor positive edge
  let normal : Canonical := (directions next).val
  have incoming : 0 < Collar.projection (coordinates (Predecessor.cyclicPredecessor positive next))
      (coordinates next) normal := by
    simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using (directions next).property.1
  have transported := congrArg (fun index : Fin count =>
    Collar.projection (coordinates index) (coordinates next) normal) (Successor.predecessor_successor positive edge)
  constructor
  · simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using (directions edge).property.2
  · exact incoming.trans_eq transported

/-- A commonly paid offset chord misses every original closed boundary edge on either side.

The retained nonneighbor floor supplies the original independent-parameter
separation laws. The selected edge is excluded by its two strict side
readings, the neighbors by their original corner directions, and every
remaining edge by synchronized displacement below that same retained floor.
-/
theorem offset_chord_disjoint {positive : 0 < count} {coordinates : Fin count → Canonical}
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : NonneighborBound positive coordinates allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (vertexPaid : ∀ vertex : Fin count, width ≤ Collar.displacementRequest (directions vertex).val allowance)
    (edgePaid : ∀ edge : Fin count, width ≤ Collar.edgeRequest (coordinates edge)
      (coordinates (Successor.cyclicSuccessor positive edge)) (directions edge).val
      (directions (Successor.cyclicSuccessor positive edge)).val)
    (selected edge : Fin count) (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    (point positive coordinates edge sourceTime ≠
      line (Collar.point (coordinates selected) (directions selected).val width)
        (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
          (directions (Successor.cyclicSuccessor positive selected)).val width -
          Collar.point (coordinates selected) (directions selected).val width) queryTime) ∧
    (point positive coordinates edge sourceTime ≠
      line (Collar.point (coordinates selected) (-(directions selected).val) width)
        (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
          (-(directions (Successor.cyclicSuccessor positive selected)).val) width -
          Collar.point (coordinates selected) (-(directions selected).val) width) queryTime) := by
  by_cases same : edge = selected
  · subst edge
    exact Collar.offset_chord_disjoint_source _ _ _ _ widthPositive
      (directions_forward directions selected).1 (directions_forward directions selected).2
      sourceTime queryTime queryUnit
  · let next := Successor.cyclicSuccessor positive selected
    let lastDirection : Segment.ForwardDirection (coordinates selected) (coordinates next)
        (coordinates (Successor.cyclicSuccessor positive next)) :=
      ⟨(directions next).val, (by
        simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using (directions_forward directions selected).2),
        (directions next).property.2⟩
    have neighbors := Collar.offset_chord_disjoint_neighbors (directions selected) lastDirection
      widthPositive (edgePaid selected) sourceTime queryTime sourceUnit queryUnit
    by_cases atNext : edge = next
    · subst edge
      exact ⟨neighbors.2.1, neighbors.2.2.2⟩
    · by_cases atPrevious : Successor.cyclicSuccessor positive edge = selected
      · have original := congrArg (Predecessor.cyclicPredecessor positive) atPrevious
        rewrite [Successor.predecessor_successor] at original
        unfold point
        rewrite [atPrevious, original]
        exact ⟨neighbors.1, neighbors.2.2.1⟩
      · have nonneighbors : selected ≠ edge ∧ Successor.cyclicSuccessor positive selected ≠ edge ∧
            Successor.cyclicSuccessor positive edge ≠ selected :=
          ⟨Ne.symm same, Ne.symm atNext, atPrevious⟩
        let prepared : Segment.Separation (coordinates selected) (coordinates next)
            (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge)) :=
          ⟨allowance, allowancePositive, separated selected edge nonneighbors⟩
        have leftPaid (vertex : Fin count) :
            width ≤ Collar.displacementRequest (-(directions vertex).val) allowance := by
          rewrite [Collar.displacementRequest_neg]
          exact vertexPaid vertex
        exact ⟨prepared.disjoint_chord _ _
            (Collar.point_close _ _ widthPositive (vertexPaid selected))
            (Collar.point_close _ _ widthPositive (vertexPaid next)) queryTime sourceTime queryUnit sourceUnit,
          prepared.disjoint_chord _ _
            (Collar.point_close _ _ widthPositive (leftPaid selected))
            (Collar.point_close _ _ widthPositive (leftPaid next)) queryTime sourceTime queryUnit sourceUnit⟩

end Purelib.Geometry.Rational.Polygon.Boundary
