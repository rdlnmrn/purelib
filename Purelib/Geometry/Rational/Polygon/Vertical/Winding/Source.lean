module

public import Purelib.Geometry.Rational.Polygon.Vertical.Winding
import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Triangle
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The original directed polygon sides of the checked exterior winding -/

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning (AffineRays)

variable {loops : List (List (Point Rational))}

/-- The directed coordinate velocity of one original side before any clock cuts. -/
@[expose] public def Edge.velocity (edge : Edge) : Pair Rational 1 :=
  ⟨edge.finish.x - edge.start.x, edge.finish.y - edge.start.y⟩

/-- An original side with distinct endpoints has nonzero velocity. -/
public theorem Edge.velocity_ne_zero (edge : Edge) (different : edge.start ≠ edge.finish) :
    edge.velocity ≠ 0 := by
  intro zero
  have real : edge.finish.x - edge.start.x = 0 := congrArg Pair.re zero
  have imaginary : edge.finish.y - edge.start.y = 0 := congrArg Pair.im zero
  have equal (left right : Rational) (zero : right - left = 0) : left = right := by
    have read := congrArg (fun value : Rational => value + left) zero
    rw [show right - left + left = right by ring1, zero_add] at read
    exact read.symm
  exact different (Point.ext (equal _ _ real) (equal _ _ imaginary))

/-- The two exact endpoints of an actual boundary occurrence determine its directed velocity. -/
private def endpointVelocity (pair : Canonical × Canonical) : Pair Rational 1 :=
  ⟨pair.2.re - pair.1.re, pair.2.im - pair.1.im⟩

/-- The actual region velocity reads both exact endpoints of its original boundary slot. -/
private theorem boundaryVelocity_eq (region : Region loops)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    AffineRays.boundaryVelocity region.vertexPoint slot = endpointVelocity (region.triangles.boundaryEdge slot) := by
  rw [region.surface.boundaryEdge_corner slot, AffineRays.boundaryVelocity_corner region.vertexPoint
    region.surface.manifold.incidence slot]
  rfl

/-- The actual clock fragment's velocity is the original side scaled by its own width. -/
private theorem fragmentVelocity_eq (fragment : SourceSegment) :
    endpointVelocity fragment.endpoints =
      Pair.scale (fragment.clock.upper - fragment.clock.lower) fragment.edge.velocity := by
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) fragment.ray_eq_scale

namespace Region

variable (region : Region loops)

/-- The incoming actual boundary slot matched to one exact source clock transition. -/
public def sourceCorner (index : Fin region.triangles.sourceTransitions.length) :
    Fin region.triangles.mesh.triangulation.boundary.length :=
  (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1

/-- Both actual boundary velocities are positive multiples of the corresponding original whole sides.

The indexed exterior match fixes each of the four endpoints and its
directed order. The scale factors are the widths of the two original
retained subsegments of the source sides.
-/
public theorem sourceCorner_velocities (index : Fin region.triangles.sourceTransitions.length) :
    let source := region.triangles.sourceTransitions.get index
    let actual := region.sourceCorner index
    AffineRays.boundaryVelocity region.vertexPoint actual =
      Pair.scale (source.1.clock.upper - source.1.clock.lower) source.1.edge.velocity ∧
    AffineRays.boundaryVelocity region.vertexPoint (region.surface.manifold.nextBoundary actual) =
      Pair.scale (source.2.clock.upper - source.2.clock.lower) source.2.edge.velocity := by
  let actualIndex := region.exteriorClockBijection.forward index
  let actual := region.surface.exteriorTransitions.get actualIndex
  let source := region.triangles.sourceTransitions.get index
  have endpoints := region.exteriorClockBijection_endpoints index
  change (⟨region.triangles.boundaryEdge actual.1, region.triangles.boundaryEdge actual.2⟩ : BoundaryStep) =
    ⟨source.1.endpoints, source.2.endpoints⟩ at endpoints
  have outgoing := (region.surface.exteriorTransition_forward actualIndex).trans
    (region.surface.boundary.traversal_forward actual.1)
  change AffineRays.boundaryVelocity region.vertexPoint actual.1 = _ ∧
    AffineRays.boundaryVelocity region.vertexPoint (region.surface.manifold.nextBoundary actual.1) = _
  rw [← outgoing]
  exact ⟨(boundaryVelocity_eq region actual.1).trans
      ((congrArg endpointVelocity (congrArg BoundaryStep.incoming endpoints)).trans (fragmentVelocity_eq source.1)),
    (boundaryVelocity_eq region actual.2).trans
      ((congrArg endpointVelocity (congrArg BoundaryStep.outgoing endpoints)).trans (fragmentVelocity_eq source.2))⟩

end Region

namespace Region.WindingCheck

variable {region : Region loops} (check : region.WindingCheck)

/-- The actual exterior slot has the lifted turn of the original two whole side directions.

The source scan retains the two uncut velocities. Each actual mesh-edge
velocity differs only by its own positive subsegment width. The
conclusion identifies both complete signed lifts, including straight turns.
-/
public theorem sourceCorner_turn (accepted : check.fans.Accepted)
    (index : Fin region.triangles.sourceTransitions.length) :
    let transition := region.triangles.sourceTransitions.get index
    let first := transition.1.edge.velocity
    let last := transition.2.edge.velocity
    ∀ (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0),
      (Direction.ofPair first firstNonzero).opposite ≠ Direction.ofPair last lastNonzero →
      ∀ reference : Comparison (Comparison.raySegment first last) 1,
        check.exteriorTurn (region.sourceCorner index) = reference.traversal.turn := by
  dsimp only
  intro firstNonzero lastNonzero nonreversing reference
  let transition := region.triangles.sourceTransitions.get index
  let first := transition.1.edge.velocity
  let last := transition.2.edge.velocity
  let firstScale := transition.1.clock.upper - transition.1.clock.lower
  let lastScale := transition.2.clock.upper - transition.2.clock.lower
  let slot := region.sourceCorner index
  let surface := region.surface.manifold
  let link := AffineRays.LinkReadings.exteriorLink surface slot
  let actual : Comparison (AffineRays.cornerEdge region.vertexPoint link) 1 :=
    check.fans.exteriorScan accepted (by decide +kernel) slot
  have velocities := region.sourceCorner_velocities index
  have firstRead : AffineRays.incomingVelocity (parameter := 1) region.vertexPoint link =
      Pair.scale firstScale first :=
    (AffineRays.LinkReadings.incomingVelocity_exteriorLink region.vertexPoint surface slot).trans velocities.1
  have lastRead : AffineRays.outgoingVelocity (parameter := 1) region.vertexPoint link =
      Pair.scale lastScale last :=
    (AffineRays.LinkReadings.outgoingVelocity_exteriorLink region.vertexPoint surface slot).trans velocities.2
  have edge : AffineRays.cornerEdge region.vertexPoint link =
      Comparison.raySegment (Pair.scale firstScale first) (Pair.scale lastScale last) := by
    change Comparison.raySegment (AffineRays.incomingVelocity region.vertexPoint link)
      (AffineRays.outgoingVelocity region.vertexPoint link) = _
    rw [firstRead, lastRead]
  let transported := actual.cast edge
  have equal : transported.traversal.turn = reference.traversal.turn :=
    Comparison.raySegment_turn_scale first last firstNonzero lastNonzero nonreversing firstScale lastScale
      (Arithmetic.sub_pos_direct transition.1.clock.ordered) (Arithmetic.sub_pos_direct transition.2.clock.ordered)
      reference transported
  have exterior : check.exteriorTurn slot = actual.traversal.turn := check.exteriorTurn_eq_scan accepted slot
  have cast : transported.traversal.turn = actual.traversal.turn := Comparison.cast_turn edge actual
  exact exterior.trans (cast.symm.trans equal)

/-- An actual exterior transition within one original directed side has no lifted turn. -/
public theorem sourceCorner_straight (accepted : check.fans.Accepted)
    (index : Fin region.triangles.sourceTransitions.length)
    (same : (region.triangles.sourceTransitions.get index).1.edge =
      (region.triangles.sourceTransitions.get index).2.edge) :
    check.exteriorTurn (region.sourceCorner index) = Lifted.zero (by decide +kernel) := by
  let source := region.triangles.sourceTransitions.get index
  have endpoints := region.triangles.sourceTransition_edges index
  obtain ⟨entry, bounded, found⟩ := Membership.getElem_of_mem endpoints.1
  have original := region.sweep.nonconstant ⟨entry, bounded⟩
  have nonzero : source.1.edge.velocity ≠ 0 :=
    source.1.edge.velocity_ne_zero (found ▸ original)
  have velocities := region.sourceCorner_velocities index
  have outgoing := velocities.2
  rw [← same] at outgoing
  have zero := check.fans.exteriorTurn_same_side accepted (by decide +kernel) (region.sourceCorner index)
    source.1.edge.velocity nonzero _ _ (Arithmetic.sub_pos_direct source.1.clock.ordered)
    (Arithmetic.sub_pos_direct source.2.clock.ordered) velocities.1 outgoing
  exact (check.exteriorTurn_eq_scan accepted (region.sourceCorner index)).trans
    ((check.fans.exteriorTurn_eq_scan accepted (by decide +kernel) (region.sourceCorner index)).symm.trans zero)

/-- Reading the actual lifted exterior turns in original clock order gives the same integer Euler turn.

The retained boundary bijection covers every incoming slot exactly once.
Each summand still uses the original accepted affine fan of that slot.
-/
public theorem sourceWinding (accepted : check.fans.Accepted) :
    Lifted.sum (by decide +kernel) check.exteriorTurn (List.ofFn region.sourceCorner) =
      Lifted.integerTurns (by decide +kernel) region.triangles.mesh.triangulation.eulerCharacteristic := by
  let transitions := region.surface.exteriorTransitions
  let incoming (index : Fin transitions.length) := (transitions.get index).1
  have order : List.Perm (List.ofFn region.sourceCorner) (List.ofFn incoming) :=
    region.exteriorClockBijection.ofFn_perm incoming
  have slots : List.ofFn incoming = transitions.map Prod.fst :=
    (OfFn.Basic.map_ofFn (function := transitions.get) (transform := Prod.fst)).symm.trans
      (congrArg (List.map Prod.fst) (OfFn.Basic.ofFn_getElem transitions))
  exact (Lifted.sum_permutation (by decide +kernel) check.exteriorTurn order).trans
    ((congrArg (Lifted.sum (by decide +kernel) check.exteriorTurn)
      (slots.trans region.surface.exteriorTransitions_first)).trans (check.exteriorWinding accepted))

/-- Extra equal-side transitions at the retained split clocks contribute zero to the original corner sum. -/
private theorem sum_blocks (read : Edge × Edge → Lifted 1)
    (straight : ∀ edge, read (edge, edge) = Lifted.zero (by decide +kernel))
    (count : Edge → Nat) (corners : List (Edge × Edge)) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive read
      (corners.flatMap (fun pair => List.replicate (count pair.1) (pair.1, pair.1) ++ [pair])) =
      Lifted.sum positive read corners := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  have repeated (edge : Edge) (length : Nat) :
      Lifted.sum positive read (List.replicate length (edge, edge)) = Lifted.zero positive := by
    induction length with
    | zero => rfl
    | succ length retained =>
      rw [List.replicate_succ]
      change Lifted.compose (read (edge, edge)) (Lifted.sum positive read (List.replicate length _)) = _
      rw [retained, Lifted.compose_zero]
      exact straight edge
  induction corners with
  | nil => rfl
  | cons pair rest retained =>
    dsimp only at retained ⊢
    rw [Flatten.flatMap_cons, Lifted.sum_append, Lifted.sum_append, repeated, Lifted.zero_compose,
      Lifted.sum_singleton, retained]
    rfl

/-- The signed winding of all original uncut source components equals the actual polygon Euler turn.

The caller supplies the exact lift of each original pair, certified at
each matched exterior slot. Internal subdivisions of one directed side
are removed using their zero lifts; the original cyclic turn order and
the accepted affine surface are both preserved.
-/
public theorem originalWinding_components (accepted : check.fans.Accepted)
    (read : Edge × Edge → Lifted 1) (straight : ∀ edge, read (edge, edge) = Lifted.zero (by decide +kernel))
    (agree : ∀ index,
      let pair := region.triangles.sourceTransitions.get index
      check.exteriorTurn (region.sourceCorner index) = read (pair.1.edge, pair.2.edge)) :
    Lifted.sum (by decide +kernel) read region.sweep.originalTransitions =
      Lifted.integerTurns (by decide +kernel) region.triangles.mesh.triangulation.eulerCharacteristic := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let transitions := region.triangles.sourceTransitions
  let labels := fun pair : SourceSegment × SourceSegment => (pair.1.edge, pair.2.edge)
  let corners := region.sweep.originalTransitions
  let count := fun edge : Edge => (edge.segments region.sweep.axis.coordinates region.triangles.events).length - 1
  change Lifted.sum positive read corners = _
  have orders : transitions.map labels =
      corners.flatMap (fun pair => List.replicate (count pair.1) (pair.1, pair.1) ++ [pair]) :=
    region.triangles.sourceTransitions_original
  let indices := List.ofFn (fun index : Fin transitions.length => index)
  have sourceSlots : indices.map region.sourceCorner = List.ofFn region.sourceCorner :=
    OfFn.Basic.map_ofFn (function := fun index => index) (transform := region.sourceCorner)
  have sourceRows : indices.map transitions.get = transitions :=
    (OfFn.Basic.map_ofFn (function := fun index => index) (transform := transitions.get)).trans
      (OfFn.Basic.ofFn_getElem transitions)
  have each := Lifted.sum_congr positive indices
    (fun index => check.exteriorTurn (region.sourceCorner index))
    (fun index => read (labels (transitions.get index))) (fun index _ => agree index)
  have slotsSum := Lifted.sum_map positive check.exteriorTurn region.sourceCorner indices
  rw [sourceSlots] at slotsSum
  have readSum := Lifted.sum_map positive (fun row => read (labels row)) transitions.get indices
  rw [sourceRows] at readSum
  have original := Lifted.sum_map positive read labels transitions
  exact ((sum_blocks read straight count corners).symm.trans
    ((congrArg (Lifted.sum positive read) orders.symm).trans
      (original.trans (readSum.trans (each.symm.trans slotsSum.symm))))).trans (check.sourceWinding accepted)

/-- Exact geometric references on the original polygon corners determine its accepted Euler lift.

Each reference uses the two whole directed side velocities, with
nonzero and nonopposite directions. Only original corners need
references: the positive clock subdivisions within each side have
zero turn and preserve the original boundary word.
-/
public theorem originalWinding_ofCorners (accepted : check.fans.Accepted)
    (read : Edge × Edge → Lifted 1) (straight : ∀ edge, read (edge, edge) = Lifted.zero (by decide +kernel))
    (references : ∀ pair ∈ region.sweep.originalTransitions,
      ∃ (first : pair.1.velocity ≠ 0) (last : pair.2.velocity ≠ 0),
        (Direction.ofPair pair.1.velocity first).opposite ≠ Direction.ofPair pair.2.velocity last ∧
          ∃ scan : Comparison (Comparison.raySegment pair.1.velocity pair.2.velocity) 1,
            scan.traversal.turn = read pair) :
    Lifted.sum (by decide +kernel) read region.sweep.originalTransitions =
      Lifted.integerTurns (by decide +kernel) region.triangles.mesh.triangulation.eulerCharacteristic := by
  apply check.originalWinding_components accepted read straight
  intro index
  let transition := region.triangles.sourceTransitions.get index
  let pair := (transition.1.edge, transition.2.edge)
  have belongs : pair ∈ region.triangles.sourceTransitions.map (fun row => (row.1.edge, row.2.edge)) :=
    Map.mem_map.mpr ⟨transition, List.getElem_mem index.isLt, rfl⟩
  rw [region.triangles.sourceTransitions_original] at belongs
  obtain ⟨original, originalMember, expanded⟩ := Flatten.mem_flatMap.mp belongs
  rcases Membership.mem_append.mp expanded with repeated | corner
  · have same := Membership.eq_of_mem_replicate repeated
    have sides : transition.1.edge = transition.2.edge :=
      (congrArg Prod.fst same).trans (congrArg Prod.snd same).symm
    exact (check.sourceCorner_straight accepted index sides).trans
      ((congrArg read same).trans (straight original.1)).symm
  · have same : pair = original := Membership.mem_singleton.mp corner
    obtain ⟨first, last, separate, scan, turn⟩ := references pair (same.symm ▸ originalMember)
    exact (check.sourceCorner_turn accepted index first last separate scan).trans turn

/-- Specialize the complete source winding theorem to one original directed boundary component. -/
public theorem originalWinding (accepted : check.fans.Accepted) (single : loops.length = 1)
    (read : Edge × Edge → Lifted 1) (straight : ∀ edge, read (edge, edge) = Lifted.zero (by decide +kernel))
    (agree : ∀ index,
      let pair := region.triangles.sourceTransitions.get index
      check.exteriorTurn (region.sourceCorner index) = read (pair.1.edge, pair.2.edge)) :
    let sides := region.sweep.edges.filter (fun edge => decide (edge.component = 0))
    Lifted.sum (by decide +kernel) read (Edge.transitions sides) =
      Lifted.integerTurns (by decide +kernel) region.triangles.mesh.triangulation.eulerCharacteristic := by
  have original := check.originalWinding_components accepted read straight agree
  rw [region.sweep.originalTransitions_single single] at original
  exact original

end Region.WindingCheck

end Purelib.Geometry.Rational.Polygon.Vertical
