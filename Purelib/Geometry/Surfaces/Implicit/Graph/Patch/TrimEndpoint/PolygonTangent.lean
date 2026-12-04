module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Polygon
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber
public import Purelib.Data.Vector.Dependent.Subtype
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Strict original tangent and projected chord directions at implicit trim walls -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.FaceEndpoint

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (orientedValue)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box nextBox : Box} {normal nextNormal : Fin 3}
variable {patch : Patch equation box normal} {nextPatch : Patch equation nextBox nextNormal}
variable (endpoint : FaceEndpoint patch trim)

/-- The physical wall clock is either the first or the second coordinate of its cyclic graph base. -/
@[expose] public def planarClock : Axis := if endpoint.clock = (graphAxes normal).t then .x else .y

/-- Read a planar vector in the original directed wall clock. -/
@[expose] public def signedClock (ray : Canonical) : Rational :=
  orientedValue endpoint.clockAscending (endpoint.planarClock.read ray)

/-- Reading the original projected ambient tangent along the wall recovers the checked clock component. -/
public theorem projectedTangent_clock (point : Fin 3 → Rational) :
    endpoint.planarClock.read (Orientation.projectedTangent equation trim normal point) =
      endpoint.clockTangent point := by
  rw [endpoint.clockTangent_eq, Orientation.clockTangent_eq]
  unfold planarClock
  rcases graphAxes_complete normal endpoint.fiber.direction with trimX | trimY | height
  · have clockY := endpoint.eq_clock_of_off_axes (graphAxes normal).r
      (fun same => (graphAxes_distinct normal).1 (trimX.symm.trans same.symm))
      (graphAxes_distinct normal).2.2
    rw [ite_eq_left trimX, ite_eq_right (fun bad => (graphAxes_distinct normal).1 (bad.symm.trans clockY.symm))]
    rfl
  · have clockX := endpoint.eq_clock_of_off_axes (graphAxes normal).t
      (fun same => (graphAxes_distinct normal).1 (same.trans trimY))
      (graphAxes_distinct normal).2.1
    have offTrim : endpoint.fiber.direction ≠ (graphAxes normal).t :=
      fun bad => (graphAxes_distinct normal).1 (bad.symm.trans trimY)
    rw [ite_eq_left clockX.symm, ite_eq_right offTrim]
    rfl
  · exact (endpoint.slice.transverse height).elim

/-- Every original tangent observation in the chart has positive directed clock component.

The checked bound applies to every original two-equation level point and
to every finite rational reading in its original chart box.
-/
public theorem projectedTangent_pos {point : Fin 3 → Rational} (inside : box.Contains point) :
    0 < endpoint.signedClock (Orientation.projectedTangent equation trim normal point) := by
  have signed := endpoint.clockTangent_signed inside
  unfold signedClock orientedValue
  rw [endpoint.projectedTangent_clock]
  by_cases positive : endpoint.clockAscending = true
  · rw [ite_eq_left positive] at signed ⊢
    exact signed
  · rw [ite_eq_right positive] at signed ⊢
    exact (show (0 : Rational) = -0 by decide +kernel).trans_lt (Arithmetic.neg_lt_neg_direct signed)

variable {exit : FaceEndpoint patch trim} {entry : FaceEndpoint nextPatch trim}

namespace Join

variable (joined : Join exit entry)

include joined in
/-- The projection clocks on a literal common wall are the same coordinate of the common graph base. -/
public theorem planarClock_eq : exit.planarClock = entry.planarClock := by
  unfold planarClock
  have sameClock : exit.clock = entry.clock := congrArg Prod.fst joined.wall.key_eq
  rw [sameClock, congrArg (fun axis => (graphAxes axis).t) joined.wall.normal_eq]

include joined in
/-- Either chart reads the same projected tangent of the original equations at a shared physical observation. -/
public theorem projectedTangent_eq (point : Fin 3 → Rational) :
    Orientation.projectedTangent equation trim normal point =
      Orientation.projectedTangent equation trim nextNormal point :=
  congrArg (fun axis => Orientation.projectedTangent equation trim axis point) joined.wall.normal_eq

include joined in
/-- The common physical wall has the same strict tangent direction in both original charts. -/
public theorem clockAscending_eq : exit.clockAscending = entry.clockAscending := by
  let point := exit.fiber.point joined.parameter
  have before := (box.face_contains_iff exit.clock exit.upper point).mp joined.parameter_on_faces.1
  have after := (nextBox.face_contains_iff entry.clock entry.upper point).mp
    (joined.wall.inside_entry joined.parameter_on_faces.1)
  have first := exit.clockTangent_signed before.1
  have last := entry.clockTangent_signed after.1
  have same : exit.clockTangent point = entry.clockTangent point := by
    rw [← exit.projectedTangent_clock, ← entry.projectedTangent_clock, joined.planarClock_eq,
      joined.projectedTangent_eq]
  rw [← same] at last
  have noFalse : (false : Bool) ≠ true := by decide +kernel
  cases h : exit.clockAscending <;> cases k : entry.clockAscending
  · rfl
  · rw [h, ite_eq_right noFalse] at first
    rw [k, ite_eq_left rfl] at last
    exact (lt_irrefl _ (last.trans first)).elim
  · rw [h, ite_eq_left rfl] at first
    rw [k, ite_eq_right noFalse] at last
    exact (lt_irrefl _ (first.trans last)).elim
  · rfl

include joined in
/-- Projection into the directed common clock is identical for any planar vector. -/
public theorem signedClock_eq (ray : Canonical) : exit.signedClock ray = entry.signedClock ray := by
  unfold signedClock
  rw [joined.planarClock_eq, joined.clockAscending_eq]

end Join
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.FaceEndpoint

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} (closed : ClosedBank attempts) {start : Fin count}
variable (orbit : Orbit closed.permutation start)

/-- The planar chord is the actual directed displacement between the arc's two retained wall connectors. -/
public def chord (position : Fin orbit.length) : Canonical :=
  let first := closed.entryVertex orbit position
  let last := closed.exitVertex orbit position
  ⟨last.x - first.x, last.y - first.y⟩

/-- Read the two original geometric vertices of this actual directed chord. -/
public theorem chord_eq (position : Fin orbit.length) :
    closed.chord orbit position =
      ⟨(closed.exitVertex orbit position).x - (closed.entryVertex orbit position).x,
        (closed.exitVertex orbit position).y - (closed.entryVertex orbit position).y⟩ := (rfl)

/-- The original directed chord must advance in both of its original local tangent clocks. -/
@[expose] public def ChordForward (position : Fin orbit.length) (ray : Canonical) : Prop :=
  let arc := bank (orbit.node position)
  0 < arc.entry.signedClock ray ∧ 0 < arc.exit.signedClock ray

/-- Both original strict clock inequalities are exact rational comparisons. -/
public instance (position : Fin orbit.length) (ray : Canonical) :
    Decidable (closed.ChordForward orbit position ray) := by
  unfold ChordForward
  infer_instance

/-- The exact directed displacement is retained once at each original cyclic position. -/
public abbrev ChordReadings :=
  DependentVector fun position : Fin orbit.length => { ray : Canonical // ray = closed.chord orbit position }

set_option genInjectivity false in
/-- A finite chord check retains all original forward displacements or the first unpaid original clock pair. -/
public inductive ChordOutcome
  /-- At least one tested directed projection of this actual chord is nonpositive. -/
  | unresolved (readings : closed.ChordReadings orbit) (position : Fin orbit.length)
      (failed : ¬ closed.ChordForward orbit position (readings.get position).val)
  /-- Both directed projections of every retained original chord advance strictly. -/
  | ready (readings : closed.ChordReadings orbit)
      (forward : ∀ position, closed.ChordForward orbit position (readings.get position).val)

/-- Read the exact original chords once and check their local directed clock conditions. -/
public def checkChords : closed.ChordOutcome orbit :=
  let readings := DependentVector.ofFnWithEq (closed.chord orbit)
  match Check.check (fun position => closed.ChordForward orbit position (readings.get position).val) with
  | .valid forward => .ready readings forward
  | .invalid position failed => .unresolved readings position failed

/-- An original wall reading retains the exact height bracket and polynomial observations of its common midpoint. -/
public abbrev WallReadings (depth : Nat) :=
  DependentVector fun position : Fin orbit.length =>
    let joined := closed.cycleJoin orbit position
    { reading : (bank (orbit.node position)).exit.slice.Reading joined.parameter //
      reading = joined.sample depth }

/-- Retain one bounded original two-polynomial reading at each actual shared wall. -/
public def readWalls (depth : Nat) : closed.WallReadings orbit depth :=
  DependentVector.ofFnWithEq (fun position => (closed.cycleJoin orbit position).sample depth)

variable {depth : Nat} (readings : closed.WallReadings orbit depth)

/-- Read the exact original planar ambient tangent at the outgoing shared wall's retained observation. -/
public def wallTangent (position : Fin orbit.length) : Canonical :=
  Orientation.projectedTangent equation trim (bank (orbit.node position)).normal (readings.get position).val.point

/-- Each local original chart contains both of its neighboring retained rational wall observations. -/
private theorem wallPoints_inside (position : Fin orbit.length) :
    (bank (orbit.node position)).box.Contains (readings.get (orbit.previousIndex position)).val.point ∧
      (bank (orbit.node position)).box.Contains (readings.get position).val.point := by
  let incoming := orbit.previousIndex position
  have this := (closed.cycleJoin orbit incoming).sample_on_faces depth
  rw [← (readings.get incoming).property] at this
  let point : Fin 3 → Rational := (readings.get incoming).val.point
  have original : (bank (orbit.node (orbit.nextIndex incoming))).box.Contains point :=
    (bank (orbit.node (orbit.nextIndex incoming))).entry.inside_of_on_face this.2
  have same := congrArg (fun slot => (bank (orbit.node slot)).box.Contains point) (orbit.next_previousIndex position)
  exact ⟨same.mp original, (readings.get position).val.point_inside⟩

/-- In the local chart's original incoming clock, both retained wall tangents and its actual chord are strict. -/
public theorem arcHalfPlane (position : Fin orbit.length) (ray : Canonical)
    (forward : closed.ChordForward orbit position ray) :
    let endpoint := (bank (orbit.node position)).entry
    0 < endpoint.signedClock (closed.wallTangent orbit readings (orbit.previousIndex position)) ∧
      0 < endpoint.signedClock ray ∧ 0 < endpoint.signedClock (closed.wallTangent orbit readings position) := by
  let incoming := orbit.previousIndex position
  let arc := bank (orbit.node position)
  have inside := closed.wallPoints_inside orbit readings position
  have originalNormal :
      (bank (orbit.node incoming)).normal = arc.normal := by
    have joined := (closed.cycleJoin orbit incoming).wall.normal_eq
    change (bank (orbit.node incoming)).normal =
      (bank (orbit.node (orbit.nextIndex (orbit.previousIndex position)))).normal at joined
    rw [orbit.next_previousIndex] at joined
    exact joined
  have first := arc.entry.projectedTangent_pos inside.1
  have last := arc.entry.projectedTangent_pos inside.2
  have read : closed.wallTangent orbit readings incoming =
      Orientation.projectedTangent equation trim arc.normal (readings.get incoming).val.point := by
    unfold wallTangent
    exact congrArg (fun axis => Orientation.projectedTangent equation trim axis (readings.get incoming).val.point)
      originalNormal
  exact ⟨(congrArg arc.entry.signedClock read).symm ▸ first, forward.1, last⟩

/-- At a common original wall, both actual incident chords and the ambient level tangent are strict in one clock. -/
public theorem wallHalfPlane (position : Fin orbit.length) (before after : Canonical)
    (first : closed.ChordForward orbit position before)
    (last : closed.ChordForward orbit (orbit.nextIndex position) after) :
    let endpoint := (bank (orbit.node position)).exit
    0 < endpoint.signedClock before ∧ 0 < endpoint.signedClock (closed.wallTangent orbit readings position) ∧
      0 < endpoint.signedClock after := by
  let endpoint := (bank (orbit.node position)).exit
  have tangent := endpoint.projectedTangent_pos (readings.get position).val.point_inside
  exact ⟨first.2, tangent, ((closed.cycleJoin orbit position).signedClock_eq after).symm ▸ last.1⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
