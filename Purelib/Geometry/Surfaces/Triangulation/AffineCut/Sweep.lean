module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule.Whole
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Plane cuts of successive checked spatial triangulations

A cut uses the actual paired edge indices, corner positions and
incidence of its supplied source. The next cut uses the actual endpoint
of the preceding schedule with its own retained edge bank.
-/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence Slot)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (Schedule)

variable {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
  {gluing : Gluing owner} {checked : Incidence gluing}
  {points : Fin vertices → Vector3 Rational}

/-- Read the three physical corner occurrences of the indicated retained spatial face. -/
@[expose] public def faceCorners (owner : Stokes.Triangulation vertices faces)
    (points : Fin vertices → Vector3 Rational) (face : Fin faces) (slot : Fin 3) : Vector3 Rational :=
  points (⟨face, slot⟩ : Corner owner).vertex

/-- The original forward endpoints of the supplied retained paired edge. -/
@[expose] public def edgeEndpoints (owner : Stokes.Triangulation vertices faces)
    (points : Fin vertices → Vector3 Rational) (pair : Fin owner.internalEdges.length) :
    Vector3 Rational × Vector3 Rational :=
  let edge := (Slot.interior pair false : Slot owner).edge
  (points edge.start, points edge.finish)

/-- Retain the exact original root check for every actual paired edge of this source. -/
public abbrev EdgeBank (owner : Stokes.Triangulation vertices faces)
    (points : Fin vertices → Vector3 Rational) (plane : Plane3 Rational) :=
  DependentVector (fun pair : Fin owner.internalEdges.length =>
    let endpoints := edgeEndpoints owner points pair
    EdgeRoot (level plane endpoints.1) (level plane endpoints.2))

namespace EdgeBank

variable {plane : Plane3 Rational}

/-- Compute the exact affine root of every original forward paired edge once. -/
public def build (owner : Stokes.Triangulation vertices faces) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) : EdgeBank owner points plane :=
  DependentVector.ofFn fun pair =>
    let endpoints := edgeEndpoints owner points pair
    checkEdgeRoot (level plane endpoints.1) (level plane endpoints.2)

/-- Supply a position only for the same retained strict interior root of the original pair. -/
public def sample (bank : EdgeBank owner points plane) (pair : Fin owner.internalEdges.length) :
    Option (Vector3 Rational) :=
  match bank.get pair with
  | .crossing clock _ _ _ =>
    let endpoints := edgeEndpoints owner points pair
    some (segmentPoint endpoints.1 endpoints.2 clock)
  | .constant _ | .outside _ _ _ _ => none

/-- Recover the cached original crossing clock of an actual requested edge sample.

The retained forward orientation recovers the exact point and zero plane level.
-/
public def sampleClock (bank : EdgeBank owner points plane) (pair : Fin owner.internalEdges.length)
    (point : Vector3 Rational) (request : bank.sample pair = some point) :
    let endpoints := edgeEndpoints owner points pair
    { clock : Rational // (0 < clock ∧ clock < 1) ∧
      point = segmentPoint endpoints.1 endpoints.2 clock ∧ level plane point = 0 } := by
  unfold sample at request
  match tested : bank.get pair with
  | .constant _ =>
    rw [tested] at request
    cases request
  | .outside _ _ _ _ =>
    rw [tested] at request
    cases request
  | .crossing clock inside _ zero =>
    rw [tested] at request
    have placed := (Option.some.inj request).symm
    let endpoints := edgeEndpoints owner points pair
    refine ⟨clock, inside, placed, ?_⟩
    exact (congrArg (level plane) placed).trans ((level_segment plane endpoints.1 endpoints.2 clock).trans zero)

/-- A requested point uses the original strict crossing clock and lies exactly on the plane. -/
public theorem sample_onPlane (bank : EdgeBank owner points plane) (pair : Fin owner.internalEdges.length)
    (point : Vector3 Rational) (request : bank.sample pair = some point) :
    let endpoints := edgeEndpoints owner points pair
    ∃ clock, (0 < clock ∧ clock < 1) ∧ point = segmentPoint endpoints.1 endpoints.2 clock ∧ level plane point = 0 :=
  let reading := bank.sampleClock pair point request
  ⟨reading.val, reading.property⟩

/-- The retained absence of a strict crossing certifies both original endpoint levels on the same side. -/
public theorem sample_none_side (bank : EdgeBank owner points plane) (pair : Fin owner.internalEdges.length)
    (unasked : bank.sample pair = none) :
    let endpoints := edgeEndpoints owner points pair
    SameClosedSide (level plane endpoints.1) (level plane endpoints.2) := by
  unfold sample at unasked
  match read : bank.get pair with
  | .constant same => exact SameClosedSide.of_eq same
  | .outside _ _ zero missing => exact SameClosedSide.of_root_outside zero missing
  | .crossing _ _ _ _ =>
    rw [read] at unasked
    cases unasked

end EdgeBank

/-- Construct the next actual whole paired-edge schedule from this checked spatial triangulation. -/
public def cut (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational) (plane : Plane3 Rational) :
    (bank : EdgeBank owner points plane) × Schedule.Whole checked points bank.sample :=
  let bank := EdgeBank.build owner points plane
  ⟨bank, Schedule.runWhole checked points bank.sample⟩

/-- The cut endpoint runs the exact sample function from its retained original edge bank. -/
public theorem cut_run (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) :
    (cut checked points plane).2 = Schedule.runWhole checked points (cut checked points plane).1.sample := (rfl)

/-- The actual three final corners all lie on one closed side of this plane. -/
public abbrev OnSide (plane : Plane3 Rational) (corners : Fin 3 → Vector3 Rational) : Prop :=
  (∀ slot, 0 ≤ level plane (corners slot)) ∨ (∀ slot, level plane (corners slot) ≤ 0)

/-- Compatibility of all three cyclic pairs certifies a closed side for the whole triangle. -/
private theorem OnSide.ofAdjacent (plane : Plane3 Rational) (corners : Fin 3 → Vector3 Rational)
    (adjacent : ∀ slot, SameClosedSide (level plane (corners slot))
      (level plane (corners (Corner.nextPosition slot)))) : OnSide plane corners := by
  let reading := fun slot => level plane (corners slot)
  match Check.check (fun slot => 0 ≤ reading slot) with
  | .valid above => exact .inl above
  | .invalid bad missing =>
    refine .inr (fun slot => ?_)
    rcases Corner.cyclic_positions bad slot with same | later | previous
    · rw [same]
      exact (Basic.le_total 0 (reading bad)).resolve_left missing
    · rw [later]
      exact (adjacent bad).elim (fun above => (missing above.1).elim) (fun below => below.2)
    · rw [previous]
      have before := adjacent (Corner.previousPosition bad)
      rw [Corner.next_previous_position] at before
      exact before.elim (fun above => (missing above.2).elim) (fun below => below.1)

/-- The actual whole schedule conforms to its cutting plane on a closed source.

Every unchanged original pair starts on one weak side. Each requested insertion lies on
that plane and makes the new halves and radial edges share a side. After the exhaustive
original pair schedule, these properties cover every side of each actual final child.
-/
public theorem runWhole_conforms (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) (request : Fin owner.internalEdges.length → Option (Vector3 Rational))
    (unasked : ∀ pair, request pair = none → let endpoints := edgeEndpoints owner points pair
      SameClosedSide (level plane endpoints.1) (level plane endpoints.2))
    (onPlane : ∀ pair point, request pair = some point → level plane point = 0)
    (closed : owner.boundary.length = 0) :
    let run := Schedule.runWhole checked points request
    ∀ child, OnSide plane (faceCorners run.triangulation.2.2 run.point child) := by
  let run := Schedule.runWhole checked points request
  have sides := Schedule.Whole.run_closedSides checked points request
    (fun first last => SameClosedSide (level plane first) (level plane last))
    SameClosedSide.symm unasked (fun pair point requested other => by
      have fits : SameClosedSide (level plane point) (level plane other) :=
        (onPlane pair point requested).symm ▸ SameClosedSide.zero (level plane other)
      exact ⟨fits, fits.symm⟩) closed
  exact fun child => OnSide.ofAdjacent plane (faceCorners run.triangulation.2.2 run.point child)
    (fun slot => sides ⟨child, slot⟩)

/-- The exact edge bank's complete cut stays on one closed side per actual final triangle. -/
public theorem cut_conforms (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) (closed : owner.boundary.length = 0) :
    let saved := cut checked points plane
    ∀ child, OnSide plane (faceCorners saved.2.triangulation.2.2 saved.2.point child) := by
  let bank := (cut checked points plane).1
  exact runWhole_conforms checked points plane bank.sample bank.sample_none_side
    (fun pair point requested => by
      obtain ⟨_, _, _, zero⟩ := bank.sample_onPlane pair point requested
      exact zero) closed

/-- The level at an actual located point is its original convex-weighted level. -/
private theorem level_coordinates {corners : Fin 3 → Vector3 Rational} {point : Vector3 Rational}
    (plane : Plane3 Rational) (found : Coordinates corners point) :
    level plane point = sumFin (fun slot => found.val.val slot * level plane (corners slot)) := by
  let weights := found.val.val
  have normalize : weights 0 + weights 1 + weights 2 = 1 :=
    (sum_cyclic _ 0).symm.trans found.val.property.2
  have expand (read : Vector3 Rational → Rational) :
      sumFin (fun slot => weights slot * read (corners slot)) =
        weights 0 * read (corners 0) + weights 1 * read (corners 1) + weights 2 * read (corners 2) :=
    sum_cyclic _ 0
  calc
    _ = level plane (trianglePosition corners weights) := congrArg (level plane) found.property.symm
    _ = _ := by
      rw [sum_cyclic _ 0]
      change level plane (trianglePosition corners weights) =
        weights 0 * level plane (corners 0) + weights 1 * level plane (corners 1) +
          weights 2 * level plane (corners 2)
      unfold level trianglePosition
      change plane.normal.dot ⟨_, _, _⟩ + plane.constant = _
      unfold Vector3.dot
      change plane.normal.t * (sumFin _) + plane.normal.r * (sumFin _) +
        plane.normal.s * (sumFin _) + plane.constant = _
      rw [expand Vector3.t, expand Vector3.r, expand Vector3.s]
      calc
        _ = plane.normal.dot ⟨weights 0 * (corners 0).t + weights 1 * (corners 1).t + weights 2 * (corners 2).t,
              weights 0 * (corners 0).r + weights 1 * (corners 1).r + weights 2 * (corners 2).r,
              weights 0 * (corners 0).s + weights 1 * (corners 1).s + weights 2 * (corners 2).s⟩ +
            (weights 0 + weights 1 + weights 2) * plane.constant := by rw [normalize, one_mul]; rfl
        _ = _ := by unfold Vector3.dot; ring1

/-- Convex child corners preserve the already certified original plane side. -/
public theorem OnSide.refines {plane : Plane3 Rational} {parent corners : Fin 3 → Vector3 Rational}
    (prior : OnSide plane parent) (rows : (slot : Fin 3) → Coordinates parent (corners slot)) :
    OnSide plane corners := by
  rcases prior with above | below
  · exact Or.inl (fun slot => (level_coordinates plane (rows slot)).symm ▸ weight_sum_nonnegative _
      (fun corner => Arithmetic.mul_nonneg_direct ((rows slot).val.property.1 corner) (above corner)))
  · refine Or.inr (fun slot => ?_)
    rw [level_coordinates plane (rows slot)]
    have paid := sumFin_le (left := fun corner => (rows slot).val.val corner * level plane (parent corner))
      (right := fun _ => (0 : Rational)) (fun corner => by
        have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct (below corner)
          ((rows slot).val.property.1 corner)
        rw [mul_zero] at scaled
        exact scaled)
    rw [sumFin_zero] at paid
    exact paid

namespace ChildCoordinates

variable {parent corners : Fin 3 → Vector3 Rational}

/-- A checked coordinate row is available at all corners of this particular child. -/
@[expose] public def Ready : ChildCoordinates parent corners → Prop
  | .located _ => True
  | .degenerate _ | .outside _ _ => False

/-- The row availability test uses the retained exact inspection tag. -/
public instance (result : ChildCoordinates parent corners) : Decidable result.Ready := by
  cases result <;> unfold Ready <;> infer_instance

/-- Read the exact original-coordinate row of a checked child. -/
public def row (result : ChildCoordinates parent corners) (ready : result.Ready) (slot : Fin 3) :
    Coordinates parent (corners slot) := by
  cases result with
  | located coordinates => exact coordinates slot
  | degenerate _ => exact False.elim ready
  | outside _ _ => exact False.elim ready

end ChildCoordinates

variable {request : Fin owner.internalEdges.length → Option (Vector3 Rational)}

/-- The checked positions of the final child corners in their actual retained source face. -/
public abbrev CoordinateBank (run : Schedule.Whole checked points request) :=
  DependentVector (fun child : Fin run.triangulation.2.1 =>
    ChildCoordinates (faceCorners owner points (run.faceParent child))
      (faceCorners run.triangulation.2.2 run.point child))

/-- Compute each original parent's chart once, then use the exact cached chart for its children. -/
public def checkChildren (run : Schedule.Whole checked points request) : CoordinateBank run :=
  let charts := DependentVector.ofFn (fun parent : Fin faces => triangleChart (faceCorners owner points parent))
  DependentVector.ofFn fun child => checkChildCoordinates (faceCorners owner points (run.faceParent child))
    (faceCorners run.triangulation.2.2 run.point child) (charts.get (run.faceParent child))

/-- The materialized child coordinate test uses exactly the chart of its retained original face. -/
public theorem checkChildren_get (run : Schedule.Whole checked points request) (child : Fin run.triangulation.2.1) :
    (checkChildren run).get child =
      let parent := faceCorners owner points (run.faceParent child)
      let corners := faceCorners run.triangulation.2.2 run.point child
      checkChildCoordinates parent corners (triangleChart parent) := by
  unfold checkChildren
  rw [DependentVector.ofFn_get, DependentVector.ofFn_get]

set_option genInjectivity false in
/-- The actual coordinate attempts and plane checks of one requested subdivision. -/
public structure Inspection (run : Schedule.Whole checked points request) (plane : Plane3 Rational) where
  /-- The complete bank of original-coordinate checks of the actual children. -/
  coordinates : CoordinateBank run
  /-- The exact selected child that failed side checking, or all certified weak plane sides. -/
  sides : Check (fun child => OnSide plane (faceCorners run.triangulation.2.2 run.point child))

/-- Check the actual endpoint after a plane cut, retaining both geometric tests. -/
public def inspect (run : Schedule.Whole checked points request) (plane : Plane3 Rational) : Inspection run plane :=
  ⟨checkChildren run, Check.check (fun child => OnSide plane (faceCorners run.triangulation.2.2 run.point child))⟩

/-- The retained inspection uses the same coordinate bank as the standalone checker. -/
public theorem inspect_coordinates (run : Schedule.Whole checked points request) (plane : Plane3 Rational) :
    (inspect run plane).coordinates = checkChildren run := (rfl)

/-- Inspecting the actual cut of a closed mesh always certifies its newly requested plane sides. -/
public theorem inspect_cut_sides (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) (closed : owner.boundary.length = 0) :
    let saved := cut checked points plane
    ∃ sides, (inspect saved.2 plane).sides = .valid sides := by
  let saved := cut checked points plane
  let attempt := inspect saved.2 plane
  change ∃ sides, attempt.sides = .valid sides
  cases test : attempt.sides with
  | valid sides => exact ⟨sides, rfl⟩
  | invalid child failed => exact (failed (cut_conforms checked points plane closed child)).elim

namespace Inspection

variable {run : Schedule.Whole checked points request} {plane : Plane3 Rational}

set_option genInjectivity false in
/-- Successful coordinate and weak-plane tests for every actual final triangle. -/
public structure Accepted (inspection : Inspection run plane) where
  /-- The exact original inspection retained for later coordinate readbacks. -/
  tested : Inspection run plane
  /-- The retained data are the same inspection that was accepted. -/
  tested_eq : tested = inspection
  /-- Each actual child's retained original-coordinate attempt succeeded. -/
  coordinates : ∀ child, (tested.coordinates.get child).Ready
  /-- Each actual child is on one closed side of the plane. -/
  sides : ∀ child, OnSide plane (faceCorners run.triangulation.2.2 run.point child)

set_option genInjectivity false in
/-- A checked cut or the precise original index of its failed final test. -/
public inductive Outcome (inspection : Inspection run plane) where
  /-- This actual child still straddles the current plane. -/
  | straddles (child : Fin run.triangulation.2.1)
      (failure : ¬ OnSide plane (faceCorners run.triangulation.2.2 run.point child))
  /-- This actual child's retained result has a degenerate parent or an outside corner. -/
  | coordinates (child : Fin run.triangulation.2.1) (failure : ¬ (inspection.coordinates.get child).Ready)
  /-- Every actual child passed both exact tests. -/
  | accepted (certificate : Accepted inspection)

/-- Read the status of the retained tests without rebuilding the incidence, positions or original charts. -/
public def outcome (inspection : Inspection run plane) : Outcome inspection :=
  match inspection.sides with
  | .invalid child failure => .straddles child failure
  | .valid sides =>
    match Check.check (fun child => (inspection.coordinates.get child).Ready) with
    | .invalid child failure => .coordinates child failure
    | .valid coordinates => .accepted ⟨inspection, rfl, coordinates, sides⟩

namespace Accepted

variable {attempt : Inspection run plane}

/-- Read the certified original coordinates of this actual current corner. -/
public def coordinatesAt (saved : Accepted attempt) (child : Fin run.triangulation.2.1) (slot : Fin 3) :
    Coordinates (faceCorners owner points (run.faceParent child))
      (faceCorners run.triangulation.2.2 run.point child slot) :=
  (saved.tested.coordinates.get child).row (saved.coordinates child) slot

/-- Apply another plane to this actual endpoint's checked incidence and exact position bank. -/
public def next (_ : Accepted attempt) (nextPlane : Plane3 Rational) :
    (bank : EdgeBank run.triangulation.2.2 run.point nextPlane) ×
      Schedule.Whole run.incidence run.point bank.sample :=
  cut run.incidence run.point nextPlane

/-- Transport a previous plane side through each child's actual original parent coordinates. -/
public theorem refineSide (saved : Accepted attempt) (priorPlane : Plane3 Rational)
    (prior : ∀ parent, OnSide priorPlane (faceCorners owner points parent)) (child : Fin run.triangulation.2.1) :
    OnSide priorPlane (faceCorners run.triangulation.2.2 run.point child) :=
  (prior (run.faceParent child)).refines (saved.coordinatesAt child)

/-- Extend a finite inventory of certified planes after one accepted cut.

Every previous plane uses the actual source parent of the child triangle. The new plane
uses the same retained acceptance, so this theorem supplies the hypothesis for the next cut.
-/
public theorem priorSides (saved : Accepted attempt) (planes : List (Plane3 Rational))
    (prior : ∀ previous, previous ∈ planes → ∀ parent, OnSide previous (faceCorners owner points parent)) :
    ∀ previous, previous ∈ plane :: planes → ∀ child,
      OnSide previous (faceCorners run.triangulation.2.2 run.point child) := by
  intro previous member child
  rcases Membership.mem_cons.mp member with same | earlier
  · exact same.symm ▸ saved.sides child
  · exact saved.refineSide previous (prior previous earlier) child

variable {nextRequest : Fin run.triangulation.2.2.internalEdges.length → Option (Vector3 Rational)}
  {nextRun : Schedule.Whole run.incidence run.point nextRequest} {nextPlane : Plane3 Rational}
  {nextAttempt : Inspection nextRun nextPlane}

/-- Compose both checked schedules' exact corner weights to read the same physical original-face point. -/
public def composeCoordinates (first : Accepted attempt) (last : Accepted nextAttempt)
    (child : Fin nextRun.triangulation.2.1) (slot : Fin 3) :
    Coordinates (faceCorners owner points (run.faceParent (nextRun.faceParent child)))
      (faceCorners nextRun.triangulation.2.2 nextRun.point child slot) :=
  Coordinates.compose (first.coordinatesAt (nextRun.faceParent child)) (last.coordinatesAt child slot)

/-- Every exact final child remains on the formerly certified side of the first cut's plane. -/
public theorem priorSide (first : Accepted attempt) (last : Accepted nextAttempt)
    (child : Fin nextRun.triangulation.2.1) :
    OnSide plane (faceCorners nextRun.triangulation.2.2 nextRun.point child) :=
  last.refineSide plane first.sides child

end Accepted
end Inspection
end Purelib.Geometry.Surfaces.Triangulation.AffineCut
