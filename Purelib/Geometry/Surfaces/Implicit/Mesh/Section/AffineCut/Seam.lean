module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Shared original edge positions of transverse affine section cuts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AffineFaceCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {face other : Fin prepared.flat.faceCount} {plane : Plane3 Rational}

/-- Select the actual original paired slot supporting the entry or exit point. -/
@[expose] public def endpointPair (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    Fin mesh.owner.internalEdges.length :=
  if exit then saved.arc.exit else saved.arc.entry

/-- Select the direction at which the original face traverses the chosen endpoint pair. -/
@[expose] public def endpointSide (saved : AffineFaceCut mesh face plane) (exit : Bool) : Bool :=
  if exit then saved.arc.exitSide else saved.arc.entrySide

/-- Read the cut position at the selected endpoint of the chord. -/
@[expose] public def endpoint (saved : AffineFaceCut mesh face plane) (exit : Bool) : Vector3 Rational :=
  if exit then saved.point 1 else saved.point 0

/-- The cut clock follows the chosen edge's actual oriented occurrence. -/
@[expose] public def endpointClock (saved : AffineFaceCut mesh face plane) (exit : Bool) : Rational :=
  if exit then 1 - saved.crossing.exitClock else saved.crossing.entryClock

/-- Each chosen endpoint lies strictly inside its actual oriented mesh edge. -/
public theorem endpointClock_inside (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    0 < saved.endpointClock exit ∧ saved.endpointClock exit < 1 := by
  cases exit
  · exact saved.crossing.entryClock_inside
  · have inside := saved.crossing.exitClock_inside
    show 0 < 1 - saved.crossing.exitClock ∧ 1 - saved.crossing.exitClock < 1
    exact ⟨Arithmetic.sub_pos_direct inside.2,
      (Arithmetic.sub_lt_sub_left_direct inside.1 1).trans_eq (by ring1)⟩

/-- The two oriented endpoint occurrences lie at their exact named face corners. -/
private theorem endpointCorner (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    mesh.manifold.incidence.corner (.interior (saved.endpointPair exit) (saved.endpointSide exit)) =
      ⟨face, if exit then Corner.previousPosition saved.crossing.apex else saved.crossing.apex⟩ := by
  cases exit
  · exact saved.entry
  · exact saved.exit

/-- The original physical point on a unit-clock segment between two values. -/
@[expose] public def segmentPoint (first last : Vector3 Rational) (time : Rational) : Vector3 Rational :=
  AffineCut.segmentPoint first last time

/-- The rational segment is unchanged when both its endpoints and clock are reversed. -/
private theorem mix_reverse (first last : Vector3 Rational) (time : Rational) :
    segmentPoint last first time = segmentPoint first last (1 - time) := by
  unfold segmentPoint
  apply Vector3.ext
  · change (1 - time) * last.t + time * first.t = (1 - (1 - time)) * first.t + (1 - time) * last.t
    ring1
  · change (1 - time) * last.r + time * first.r = (1 - (1 - time)) * first.r + (1 - time) * last.r
    ring1
  · change (1 - time) * last.s + time * first.s = (1 - (1 - time)) * first.s + (1 - time) * last.s
    ring1

/-- Read one original spatial vertex from its retained section mesh edge key. -/
@[expose] public def oldPosition (prepared : Prepared input equation) (proposal : MeshProposal prepared.flat.source)
    (vertex : Fin proposal.vertexCount) : Vector3 Rational :=
  (proposal.keys vertex).position prepared.ambient.proposal.positions

/-- Its original geometric chord endpoint reads the original paired slot at the same exact clock. -/
public theorem endpoint_position (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    let edge := (Slot.interior (saved.endpointPair exit) (saved.endpointSide exit) : Slot mesh.owner).edge
    saved.endpoint exit =
      segmentPoint (oldPosition prepared proposal edge.start) (oldPosition prepared proposal edge.finish)
        (saved.endpointClock exit) := by
  let apex := saved.crossing.apex
  let next := Corner.nextPosition apex
  let previous := Corner.previousPosition apex
  let position := if exit then previous else apex
  let corner : Corner mesh.owner := ⟨face, position⟩
  let edge := (Slot.interior (saved.endpointPair exit) (saved.endpointSide exit) : Slot mesh.owner).edge
  let value := fun slot => (prepared.flat.source face slot).position prepared.ambient.proposal.positions
  have reads := saved.endpointCorner exit
  have once : edge = corner.edge :=
    (mesh.manifold.incidence.corner_edge _).symm.trans (congrArg Corner.edge reads)
  have first : oldPosition prepared proposal corner.vertex = value position :=
    mesh.corner_position prepared.ambient.proposal.positions corner
  have last : oldPosition prepared proposal corner.next.vertex = value (Corner.nextPosition position) :=
    mesh.corner_position prepared.ambient.proposal.positions corner.next
  change saved.endpoint exit =
    segmentPoint (oldPosition prepared proposal edge.start) (oldPosition prepared proposal edge.finish)
      (saved.endpointClock exit)
  rw [once]
  change saved.endpoint exit =
    segmentPoint (oldPosition prepared proposal corner.vertex) (oldPosition prepared proposal corner.next.vertex)
      (saved.endpointClock exit)
  rw [first, last]
  cases exit
  · change saved.point 0 = segmentPoint (value apex) (value next) saved.crossing.entryClock
    unfold point
    rw [prepared.linearPosition_coordinates _ _]
    have weights := saved.crossing.weights_readings 0
    have read (coord : Vector3 Rational → Rational) :
        sumFin (fun slot => saved.crossing.weights 0 slot * coord (value slot)) =
          (1 - saved.crossing.entryClock) * coord (value apex) + saved.crossing.entryClock * coord (value next) := by
      rw [AffineCut.sum_cyclic _ apex, weights.1, weights.2.1, weights.2.2]
      ring1
    exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)
  · change saved.point 1 =
      segmentPoint (value previous) (value (Corner.nextPosition previous)) (1 - saved.crossing.exitClock)
    rw [Corner.next_previous_position]
    unfold point
    rw [prepared.linearPosition_coordinates _ _]
    have weights := saved.crossing.weights_readings 1
    have read (coord : Vector3 Rational → Rational) :
        sumFin (fun slot => saved.crossing.weights 1 slot * coord (value slot)) =
          (1 - (1 - saved.crossing.exitClock)) * coord (value previous) +
            (1 - saved.crossing.exitClock) * coord (value apex) := by
      rw [AffineCut.sum_cyclic _ apex, weights.1, weights.2.1, weights.2.2]
      ring1
    exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- Read the physical value of an ambient plane at a spatial point. -/
@[expose] public def level (plane : Plane3 Rational) (point : Vector3 Rational) : Rational :=
  AffineCut.level plane point

/-- The exact endpoint is an original zero of the affine ambient level. -/
private theorem endpoint_zero (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    level plane (saved.endpoint exit) = 0 := by
  cases exit
  · exact saved.point_on_plane 0 ⟨le_rfl, by decide +kernel⟩
  · exact saved.point_on_plane 1 ⟨by decide +kernel, le_rfl⟩

/-- A checked crossing gives different original plane levels at its two original edge vertices. -/
private theorem edge_levels_ne (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    let edge := (Slot.interior (saved.endpointPair exit) (saved.endpointSide exit) : Slot mesh.owner).edge
    level plane (oldPosition prepared proposal edge.start) ≠
      level plane (oldPosition prepared proposal edge.finish) := by
  let pos := if exit then Corner.previousPosition saved.crossing.apex else saved.crossing.apex
  let corner : Corner mesh.owner := ⟨face, pos⟩
  let edge := (Slot.interior (saved.endpointPair exit) (saved.endpointSide exit) : Slot mesh.owner).edge
  have once : edge = corner.edge :=
    (mesh.manifold.incidence.corner_edge _).symm.trans (congrArg Corner.edge (saved.endpointCorner exit))
  have start := mesh.corner_position prepared.ambient.proposal.positions corner
  have finish := mesh.corner_position prepared.ambient.proposal.positions corner.next
  change level plane (oldPosition prepared proposal edge.start) ≠
    level plane (oldPosition prepared proposal edge.finish)
  rw [once]
  change level plane ((proposal.keys corner.vertex).position prepared.ambient.proposal.positions) ≠
    level plane ((proposal.keys corner.next.vertex).position prepared.ambient.proposal.positions)
  rw [start, finish]
  change prepared.affineFaceLevels face plane pos ≠ prepared.affineFaceLevels face plane (Corner.nextPosition pos)
  cases exit
  · intro equal
    exact (saved.crossing.fits.1.trans saved.crossing.fits.2.1).ne
      (congrArg (AffineCut.oriented saved.crossing.reverse) equal)
  · change prepared.affineFaceLevels face plane (Corner.previousPosition saved.crossing.apex) ≠ _
    change _ ≠ prepared.affineFaceLevels face plane (Corner.nextPosition (Corner.previousPosition saved.crossing.apex))
    rw [Corner.next_previous_position]
    intro equal
    exact (saved.crossing.fits.1.trans saved.crossing.fits.2.2).ne
      (congrArg (AffineCut.oriented saved.crossing.reverse) equal.symm)

/-- The plane level along the original segment reads the shared affine interpolation. -/
private theorem level_segment (plane : Plane3 Rational) (start finish : Vector3 Rational) (time : Rational) :
    level plane (segmentPoint start finish time) =
      level plane start + time * (level plane finish - level plane start) :=
  AffineCut.level_segment plane start finish time

/-- A nonconstant edge has a unique clock at which its original plane level vanishes. -/
private theorem zero_clock_unique (plane : Plane3 Rational) (start finish : Vector3 Rational)
    (different : level plane start ≠ level plane finish) (first last : Rational)
    (firstZero : level plane (segmentPoint start finish first) = 0)
    (lastZero : level plane (segmentPoint start finish last) = 0) : first = last := by
  let lower := level plane start
  let rise := level plane finish - lower
  have read (time : Rational) (zero : level plane (segmentPoint start finish time) = 0) :
      time * rise = -lower := by
    calc
      _ = level plane (segmentPoint start finish time) - lower := by
        rw [level_segment]
        change _ = lower + time * rise - lower
        ring1
      _ = _ := by rw [zero]; ring1
  exact Fraction.Field.mul_right_cancel_of_ne (AffineCut.rise_ne different)
    ((read first firstZero).trans (read last lastZero).symm)

/-- Any two exact roots on the same directed edge read the same ambient point. -/
private theorem same_zero_on_edge (plane : Plane3 Rational) (start finish : Vector3 Rational)
    (different : level plane start ≠ level plane finish) (first last : Rational)
    (firstZero : level plane (segmentPoint start finish first) = 0)
    (lastZero : level plane (segmentPoint start finish last) = 0) :
    segmentPoint start finish first = segmentPoint start finish last :=
  congrArg (segmentPoint start finish) (zero_clock_unique plane start finish different first last firstZero lastZero)

set_option genInjectivity false in
/-- An exact plane crossing on a retained original paired edge.

The directed edge is selected in the same original mesh. Both possible
orientations share the same plane and a nonconstant affine level, so an exact
zero has a unique spatial position along that pair.
-/
public structure EdgeCrossing (mesh : SectionMesh proposal) (plane : Plane3 Rational) where
  /-- The actual original paired incidence cell containing the crossing. -/
  pair : Fin mesh.owner.internalEdges.length
  /-- The direction of the original cell's traversal. -/
  side : Bool
  /-- The clock in the chosen original direction. -/
  clock : Rational
  /-- The selected crossing lies strictly inside the original paired cell. -/
  inside : 0 < clock ∧ clock < 1
  /-- The crossed original affine levels differ. -/
  different : let edge := (Slot.interior pair side : Slot mesh.owner).edge
    level plane (oldPosition prepared proposal edge.start) ≠ level plane (oldPosition prepared proposal edge.finish)
  /-- The exact point on the chosen original edge satisfies the cutting plane. -/
  zero : let edge := (Slot.interior pair side : Slot mesh.owner).edge
    level plane (segmentPoint (oldPosition prepared proposal edge.start)
      (oldPosition prepared proposal edge.finish) clock) = 0

/-- Read the exact affine point on the retained original edge in its chosen direction. -/
@[expose] public def EdgeCrossing.point (saved : EdgeCrossing mesh plane) : Vector3 Rational :=
  let edge := (Slot.interior saved.pair saved.side : Slot mesh.owner).edge
  segmentPoint (oldPosition prepared proposal edge.start) (oldPosition prepared proposal edge.finish) saved.clock

/-- Exact crossings of the same plane on the same original paired edge agree across either face direction. -/
public theorem EdgeCrossing.point_eq_of_pair (first last : EdgeCrossing mesh plane) (same : first.pair = last.pair) :
    first.point = last.point := by
  let edge := (Slot.interior first.pair first.side : Slot mesh.owner).edge
  let otherEdge := (Slot.interior last.pair last.side : Slot mesh.owner).edge
  let vertex := oldPosition prepared proposal
  have left : first.point = segmentPoint (vertex edge.start) (vertex edge.finish) first.clock := rfl
  have right : last.point = segmentPoint (vertex otherEdge.start) (vertex otherEdge.finish) last.clock := rfl
  have levelFirst : level plane first.point = 0 := first.zero
  have levelLast : level plane last.point = 0 := last.zero
  have firstNonconstant : level plane (vertex edge.start) ≠ level plane (vertex edge.finish) := first.different
  by_cases agreed : last.side = first.side
  · have equal : otherEdge = edge := by
      unfold edge otherEdge
      rw [← same, agreed]
    rw [equal] at right
    exact left.trans ((same_zero_on_edge plane _ _ firstNonconstant first.clock last.clock
      (left ▸ levelFirst) (right ▸ levelLast)).trans right.symm)
  · have facing : last.side = !first.side := by
      cases firstSide : first.side <;> cases lastSide : last.side
      · exact (agreed (lastSide.trans firstSide.symm)).elim
      · rfl
      · rfl
      · exact (agreed (lastSide.trans firstSide.symm)).elim
    have reverses : otherEdge = edge.reverse := by
      unfold otherEdge edge
      rw [← same, facing]
      exact Slot.opposite_edge first.pair first.side
    rw [reverses] at right
    change _ = segmentPoint (vertex edge.finish) (vertex edge.start) last.clock at right
    have retimed := right.trans (mix_reverse (vertex edge.start) (vertex edge.finish) last.clock)
    exact left.trans ((same_zero_on_edge plane _ _ firstNonconstant first.clock (1 - last.clock)
      (left ▸ levelFirst) (retimed ▸ levelLast)).trans retimed.symm)

/-- Read both original endpoints of a paired cell in its stored forward direction. -/
@[expose] public def edgeEndpoints (mesh : SectionMesh proposal) (pair : Fin mesh.owner.internalEdges.length) :
    Vector3 Rational × Vector3 Rational :=
  let edge := (Slot.interior pair false : Slot mesh.owner).edge
  (oldPosition prepared proposal edge.start, oldPosition prepared proposal edge.finish)

set_option genInjectivity false in
/-- The exact plane cut of one original paired edge in its stored forward direction.

A constant level keeps its exact equality. A nonconstant root either lies
strictly in the original edge or retains its exact clock with a failed strict
interior test. Only a strictly interior root requests a new vertex.
-/
public inductive EdgeInspection (mesh : SectionMesh proposal) (plane : Plane3 Rational)
    (pair : Fin mesh.owner.internalEdges.length) where
  /-- Both original endpoints read the same level, so no interior vertex is needed. -/
  | constant (same : level plane (edgeEndpoints mesh pair).1 = level plane (edgeEndpoints mesh pair).2)
  /-- The exact nonconstant root is on an existing endpoint or beyond the original edge. -/
  | outside (clock : Rational)
      (zero : level plane (segmentPoint (edgeEndpoints mesh pair).1 (edgeEndpoints mesh pair).2 clock) = 0)
      (missing : ¬ (0 < clock ∧ clock < 1))
  /-- A new vertex is requested at the exact original interior crossing. -/
  | crossing (saved : EdgeCrossing mesh plane) (original : saved.pair = pair)

/-- Check the plane against the cached positions of the actual original forward endpoints. -/
public def checkEdge (mesh : SectionMesh proposal) (plane : Plane3 Rational)
    (pair : Fin mesh.owner.internalEdges.length) : EdgeInspection mesh plane pair := by
  let endpoints := edgeEndpoints mesh pair
  let first := level plane endpoints.1
  let last := level plane endpoints.2
  match AffineCut.checkEdgeRoot first last with
  | .constant equal => exact .constant equal
  | .outside clock _ zero missing =>
    exact .outside clock ((level_segment plane endpoints.1 endpoints.2 clock).trans zero) missing
  | .crossing clock inside different zero =>
    exact .crossing ⟨pair, false, clock, inside, different,
      (level_segment plane endpoints.1 endpoints.2 clock).trans zero⟩ rfl

/-- Both points lie in the same closed halfspace of this original plane. -/
public abbrev SameClosedSide (plane : Plane3 Rational) (first last : Vector3 Rational) : Prop :=
  AffineCut.SameClosedSide (level plane first) (level plane last)

namespace EdgeInspection

variable {pair : Fin mesh.owner.internalEdges.length}

/-- Only a genuine interior crossing requests an appended vertex of the original pair. -/
@[expose] public def sample : EdgeInspection mesh plane pair → Option (Vector3 Rational)
  | .constant _ => none
  | .outside _ _ _ => none
  | .crossing saved _ => some saved.point

/-- The strict witness can be read in the forward direction of the same original edge. -/
private theorem forward (saved : EdgeCrossing mesh plane) (same : saved.pair = pair) :
    level plane (edgeEndpoints mesh pair).1 ≠ level plane (edgeEndpoints mesh pair).2 ∧
    ∃ clock, (0 < clock ∧ clock < 1) ∧
      level plane (segmentPoint (edgeEndpoints mesh pair).1 (edgeEndpoints mesh pair).2 clock) = 0 := by
  let edge := (Slot.interior saved.pair saved.side : Slot mesh.owner).edge
  let original := (Slot.interior pair false : Slot mesh.owner).edge
  let vertex := oldPosition prepared proposal
  have different : level plane (vertex edge.start) ≠ level plane (vertex edge.finish) := saved.different
  have zero : level plane (segmentPoint (vertex edge.start) (vertex edge.finish) saved.clock) = 0 := saved.zero
  cases direction : saved.side
  · have read : edge = original := by unfold edge original; rw [same, direction]
    rw [read] at different zero
    exact ⟨different, saved.clock, saved.inside, zero⟩
  · have read : edge = original.reverse := by
      unfold edge original
      rw [same, direction]
      exact Slot.opposite_edge pair false
    rw [read] at different zero
    change level plane (vertex original.finish) ≠ level plane (vertex original.start) at different
    change level plane (segmentPoint (vertex original.finish) (vertex original.start) saved.clock) = 0 at zero
    rw [mix_reverse] at zero
    have endClock : 1 - saved.clock < 1 := by
      have strict := Arithmetic.sub_lt_sub_left_direct saved.inside.1 1
      rwa [show (1 : Rational) - 0 = 1 by ring1] at strict
    exact ⟨fun equal => different equal.symm, 1 - saved.clock,
      ⟨Arithmetic.sub_pos_direct saved.inside.2, endClock⟩, zero⟩

/-- The original pair inspection requests exactly any retained incident interior crossing on that same pair. -/
public theorem sample_eq (read : EdgeInspection mesh plane pair) (saved : EdgeCrossing mesh plane)
    (same : saved.pair = pair) : read.sample = some saved.point := by
  cases read with
  | constant equal => exact ((forward saved same).1 equal).elim
  | outside clock zero missing =>
    have forwardRead := forward saved same
    rcases forwardRead.2 with ⟨expected, inside, exactZero⟩
    have clocks := zero_clock_unique plane (edgeEndpoints mesh pair).1 (edgeEndpoints mesh pair).2
      forwardRead.1 expected clock exactZero zero
    exact (missing (clocks ▸ inside)).elim
  | crossing actual pair_eq =>
    exact congrArg some (actual.point_eq_of_pair saved (pair_eq.trans same.symm))

/-- Equal original endpoint levels require no inserted edge vertex. -/
public theorem sample_none_of_equal (read : EdgeInspection mesh plane pair)
    (equal : level plane (edgeEndpoints mesh pair).1 = level plane (edgeEndpoints mesh pair).2) :
    read.sample = none := by
  cases read with
  | constant _ => rfl
  | outside _ _ _ => rfl
  | crossing saved original => exact ((forward saved original).1 equal).elim

/-- An original endpoint already on the plane never requests an interior split of its own paired edge. -/
public theorem sample_none_of_endpoint (read : EdgeInspection mesh plane pair) (side : Bool)
    (zero : let edge := (Slot.interior pair side : Slot mesh.owner).edge
      level plane (oldPosition prepared proposal edge.start) = 0 ∨
      level plane (oldPosition prepared proposal edge.finish) = 0) : read.sample = none := by
  cases read with
  | constant _ => rfl
  | outside _ _ _ => rfl
  | crossing saved original =>
    exfalso
    let endpoints := edgeEndpoints mesh pair
    let current := (Slot.interior pair side : Slot mesh.owner).edge
    let forwardEdge := (Slot.interior pair false : Slot mesh.owner).edge
    let readVertex := oldPosition prepared proposal
    have endpointZero : level plane endpoints.1 = 0 ∨ level plane endpoints.2 = 0 := by
      cases direction : side
      · change level plane (readVertex current.start) = 0 ∨ level plane (readVertex current.finish) = 0 at zero
        have same : current = forwardEdge := by unfold current forwardEdge; rw [direction]
        rw [same] at zero
        exact zero
      · change level plane (readVertex current.start) = 0 ∨ level plane (readVertex current.finish) = 0 at zero
        have reverses : current = forwardEdge.reverse := by
          unfold current forwardEdge
          rw [direction]
          exact Slot.opposite_edge pair false
        rw [reverses] at zero
        exact zero.elim Or.inr Or.inl
    have found := forward saved original
    rcases found.2 with ⟨clock, unit, exactZero⟩
    rcases endpointZero with first | last
    · have boundaryZero : level plane (segmentPoint endpoints.1 endpoints.2 0) = 0 := by
        rw [level_segment, first]
        ring1
      have same := zero_clock_unique plane endpoints.1 endpoints.2 found.1 clock 0 exactZero boundaryZero
      exact unit.1.ne' same
    · have boundaryZero : level plane (segmentPoint endpoints.1 endpoints.2 1) = 0 := by
        rw [level_segment, last]
        ring1
      have same := zero_clock_unique plane endpoints.1 endpoints.2 found.1 clock 1 exactZero boundaryZero
      exact unit.2.ne same

/-- Strictly same-side endpoint readings cannot request a split on that original edge. -/
public theorem sample_none_of_same_sign (read : EdgeInspection mesh plane pair) (side sign : Bool)
    (first : let edge := (Slot.interior pair side : Slot mesh.owner).edge
      0 < AffineCut.oriented sign (level plane (oldPosition prepared proposal edge.start)))
    (last : let edge := (Slot.interior pair side : Slot mesh.owner).edge
      0 < AffineCut.oriented sign (level plane (oldPosition prepared proposal edge.finish))) : read.sample = none := by
  cases read with
  | constant _ => rfl
  | outside _ _ _ => rfl
  | crossing saved original =>
    exfalso
    let endpoints := edgeEndpoints mesh pair
    let current := (Slot.interior pair side : Slot mesh.owner).edge
    let forwardEdge := (Slot.interior pair false : Slot mesh.owner).edge
    let reading := fun vertex => AffineCut.oriented sign (level plane (oldPosition prepared proposal vertex))
    have positive : 0 < reading current.start ∧ 0 < reading current.finish := ⟨first, last⟩
    have orientation : 0 < AffineCut.oriented sign (level plane endpoints.1) ∧
        0 < AffineCut.oriented sign (level plane endpoints.2) := by
      cases direction : side
      · have same : current = forwardEdge := by unfold current forwardEdge; rw [direction]
        rw [same] at positive
        exact positive
      · have backwards : current = forwardEdge.reverse := by
          unfold current forwardEdge
          rw [direction]
          exact Slot.opposite_edge pair false
        rw [backwards] at positive
        exact ⟨positive.2, positive.1⟩
    have existsForward := (forward saved original).2
    rcases existsForward with ⟨clock, inside, zero⟩
    let entry := level plane endpoints.1
    let exit := level plane endpoints.2
    have readback : AffineCut.oriented sign (level plane (segmentPoint endpoints.1 endpoints.2 clock)) =
        (1 - clock) * AffineCut.oriented sign entry + clock * AffineCut.oriented sign exit := by
      rw [level_segment]
      cases sign
      · change entry + clock * (exit - entry) = (1 - clock) * entry + clock * exit
        ring1
      · change -(entry + clock * (exit - entry)) = (1 - clock) * -entry + clock * -exit
        ring1
    have strict := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct inside.2) orientation.1)
      (Arithmetic.mul_pos_direct inside.1 orientation.2).le
    have orientedZero : AffineCut.oriented sign 0 = 0 := by
      cases sign
      · rfl
      · change -(0 : Rational) = 0
        ring1
    rw [zero, orientedZero] at readback
    exact (lt_irrefl (0 : Rational)) (strict.trans_eq readback.symm)

/-- Each actual requested sample lies exactly on the original cutting plane. -/
public theorem sample_level_zero (read : EdgeInspection mesh plane pair) (sample : Vector3 Rational)
    (requested : read.sample = some sample) : level plane sample = 0 := by
  cases read with
  | constant _ => cases requested
  | outside _ _ _ => cases requested
  | crossing saved _ =>
    have same : saved.point = sample := Option.some.inj requested
    exact (congrArg (level plane) same).symm.trans saved.zero

/-- An unrequested original edge already has both endpoints on a single closed side. -/
public theorem sample_none_side (read : EdgeInspection mesh plane pair) (unasked : read.sample = none) :
    SameClosedSide plane (edgeEndpoints mesh pair).1 (edgeEndpoints mesh pair).2 := by
  cases read with
  | constant same => exact AffineCut.SameClosedSide.of_eq same
  | outside clock zero missing =>
    let endpoints := edgeEndpoints mesh pair
    exact AffineCut.SameClosedSide.of_root_outside
      ((level_segment plane endpoints.1 endpoints.2 clock).symm.trans zero) missing
  | crossing saved _ => cases unasked

end EdgeInspection

/-- Retain the actual paired crossing at one end of a transverse affine cut. -/
public def edgeCrossing (saved : AffineFaceCut mesh face plane) (exit : Bool) : EdgeCrossing mesh plane :=
  ⟨saved.endpointPair exit, saved.endpointSide exit, saved.endpointClock exit, saved.endpointClock_inside exit,
    edge_levels_ne saved exit,
    (congrArg (level plane) (saved.endpoint_position exit)).symm.trans (endpoint_zero saved exit)⟩

/-- The paired edge of the retained crossing is the original chosen transverse endpoint pair. -/
public theorem edgeCrossing_pair (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    (saved.edgeCrossing exit).pair = saved.endpointPair exit := (rfl)

/-- The retained crossing reads the same point as the original transverse chord endpoint. -/
public theorem edgeCrossing_point (saved : AffineFaceCut mesh face plane) (exit : Bool) :
    (saved.edgeCrossing exit).point = saved.endpoint exit := (saved.endpoint_position exit).symm

/-- Both transverse affine cuts select the same point on a shared original paired edge. -/
public theorem endpoint_eq_of_pair (first : AffineFaceCut mesh face plane) (last : AffineFaceCut mesh other plane)
    (firstExit lastExit : Bool) (same : first.endpointPair firstExit = last.endpointPair lastExit) :
    first.endpoint firstExit = last.endpoint lastExit :=
  (first.edgeCrossing_point firstExit).symm.trans
    (((first.edgeCrossing firstExit).point_eq_of_pair (last.edgeCrossing lastExit) same).trans
      (last.edgeCrossing_point lastExit))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AffineFaceCut
